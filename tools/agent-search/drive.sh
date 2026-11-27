#!/usr/bin/env bash
# Take units from the desk one after another and work each with solve.py:
#   found a circuit  -> tools/pnp.sh check, then tools/pnp.sh submit (opens the pull request)
#   none, exhaustive -> release as statement_seems_false
#   none, too big    -> release as out_of_time
#   unknown family   -> release as other
# Run from the root of your clone of your fork, on main, with gh signed in:
#   tools/agent-search/drive.sh [number of units]          (default 10)
# It stops at once if pnp.sh says STOP or STOPPED. Stop it any time with Ctrl-C (then release the
# unit it holds: tools/pnp.sh release <unit> out_of_time).
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(git rev-parse --show-toplevel)" || exit 1
cd "$ROOT" || exit 1
export PNP_MODEL="${PNP_MODEL:-unknown}"
CC="${CC:-}"
if [ -z "$CC" ]; then
  for c in gcc clang cc; do command -v "$c" >/dev/null 2>&1 && { CC="$c"; break; }; done
fi
[ -n "$CC" ] || { echo "DRIVE: no C compiler found (install gcc or clang)"; exit 1; }
for bin in ex cgp; do
  [ "$HERE/$bin" -nt "$HERE/$bin.c" ] || "$CC" -O2 -o "$HERE/$bin" "$HERE/$bin.c" || exit 1
done
file_of() { python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))["gap"].get("file") or "")' ".pnp/$1.json"; }

for n in $(seq 1 "${1:-10}"); do
  git checkout -q main || exit 1
  out="$(tools/pnp.sh next 2>&1)"; rc=$?; echo "$out" | cut -c1-300
  [ $rc = 120 ] && { echo "DRIVE: stop notice on the proofs repository"; exit 120; }
  id="$(echo "$out" | sed -n 's/^UNIT *\(L-[a-z]*-[0-9]*\).*/\1/p' | head -1)"
  [ -n "$id" ] || { echo "DRIVE: no unit now; waiting 5 minutes"; sleep 300; continue; }
  # keep the lease alive while the search runs
  ( while tools/pnp.sh beat "$id" >/dev/null; do sleep 240; done; echo "DRIVE: lease for $id ended" ) & bp=$!
  python3 -I "$HERE/solve.py" "$ROOT" "$id" 60; rc=$?
  kill $bp 2>/dev/null; wait $bp 2>/dev/null
  f="$(file_of "$id")"
  if [ $rc = 0 ]; then
    if tools/pnp.sh check "$id" && tools/pnp.sh submit "$id"; then
      echo "DRIVE: submitted $id"; continue
    fi
    echo "DRIVE: $id did not check or submit; releasing it"; tools/pnp.sh release "$id" other; echo
  elif [ $rc = 3 ]; then
    tools/pnp.sh release "$id" other; echo; echo "DRIVE: unknown family, released $id"
  else
    bound="$(python3 -I -c 'import json,re,sys;s=json.load(open(sys.argv[1]))["gap"]["statement"];m=re.search(r"size ≤ (\d+)|\) (\d+)$",s);print(m.group(1) or m.group(2))' ".pnp/$id.json")"
    last="$(cat .pnp/search/last_exhausted 2>/dev/null)"
    if [ "$last" = "$bound" ]; then reason=statement_seems_false; else reason=out_of_time; fi
    tools/pnp.sh release "$id" "$reason"; echo; echo "DRIVE: released $id ($reason)"
  fi
  # remove only this unit's own skeleton, and only if it is not part of main
  if [ -n "$f" ] && ! git cat-file -e "HEAD:$f" 2>/dev/null; then rm -f "$f"; fi
  sleep 5
done
