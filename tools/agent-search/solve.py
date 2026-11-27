# Classify a unit held in .pnp/<id>.json, search for a circuit, and write the Lean proof file.
# Usage: python3 -I solve.py <repo root> <unit id> [cgp seconds per core]
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
root, uid = sys.argv[1], sys.argv[2]
cgp_secs = int(sys.argv[3]) if len(sys.argv) > 3 else 120
EX_MAX = 7  # exhaustive search up to this many gates
CORES = os.cpu_count() or 4

d = json.load(open(os.path.join(root, ".pnp", uid + ".json"), encoding="utf-8"))
g = d["gap"]
st = g["statement"]

two = re.fullmatch(r"∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ "
                   r"∀ i j : Fin (\d+), C\.eval \(List\.ofFn fun k : Fin \2 => decide \(k = i ∨ k = j\)\) = "
                   r"\((\d+) : ℕ\)\.testBit \(\2 \* min i\.val j\.val \+ max i\.val j\.val\)", st)
rect = re.fullmatch(r"PEqualNP\.Represents\.RepSizeAtMost \(fun \(u : Fin (\d+)\) \(v : Fin (\d+)\) => "
                    r"\((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\) (\d+)", st)

rnot = re.fullmatch(r"∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ "
                    r"PEqualNP\.Represents\.Represents \(fun u v : Fin (\d+) => \((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\) C", st)
if rnot and rnot.group(4) == rnot.group(2):
    s, a, M = int(rnot.group(1)), int(rnot.group(2)), int(rnot.group(3)); b = a
    n = a + b
    pts = [(u, v) for u in range(a) for v in range(b)]
    ins = ["".join("1" if u == k else "0" for u, v in pts) for k in range(a)] + \
          ["".join("1" if v == k else "0" for u, v in pts) for k in range(b)]
    tgt = "".join("1" if (M >> (b * u + v)) & 1 else "0" for u, v in pts)
    ops, kind = "aon", "rectnot"
elif two:
    s, n, M = int(two.group(1)), int(two.group(2)), int(two.group(3))
    pts = [(i, j) for i in range(n) for j in range(i, n)]
    ins = ["".join("1" if k in (i, j) else "0" for i, j in pts) for k in range(n)]
    tgt = "".join("1" if (M >> (n * i + j)) & 1 else "0" for i, j in pts)
    ops, kind = "aon", "two"
elif rect and rect.group(4) == rect.group(2):
    a, b, M, s = int(rect.group(1)), int(rect.group(2)), int(rect.group(3)), int(rect.group(5))
    n = a + b
    pts = [(u, v) for u in range(a) for v in range(b)]
    ins = ["".join("1" if u == k else "0" for u, v in pts) for k in range(a)] + \
          ["".join("1" if v == k else "0" for u, v in pts) for k in range(b)]
    tgt = "".join("1" if (M >> (b * u + v)) & 1 else "0" for u, v in pts)
    ops, kind = "ao", "rect"
else:
    print("UNKNOWN FAMILY"); sys.exit(3)

if len(pts) > 128:
    print("TOO MANY POINTS"); sys.exit(3)
WORK = os.path.join(root, ".pnp", "search"); os.makedirs(WORK, exist_ok=True)
spec = os.path.join(WORK, uid + ".spec")
with open(spec, "w") as f:
    f.write("%d %d\n" % (n, len(pts)) + "\n".join(ins) + "\n" + tgt + "\n")
print("family", kind, "n", n, "bound", s, "points", len(pts))


def parse(out):
    gates, outw = [], None
    for line in out.splitlines():
        m = re.match(r"\s*w(\d+) = NOT\((\d+)\)", line)
        if m: gates.append(("not", [int(m.group(2))])); continue
        m = re.match(r"\s*w(\d+) = (AND|OR)\((\d+), (\d+)\)", line)
        if m: gates.append((m.group(2).lower(), [int(m.group(3)), int(m.group(4))])); continue
        m = re.match(r"FOUND .*out(?:put wire|=)\s*(\d+)", line)
        if m: outw = int(m.group(1))
        m = re.match(r"FOUND input wire (\d+)", line)
        if m: outw = int(m.group(1))
    return gates, outw


found = None
exhausted_upto = -1
EX_MAX = 9


def ex_parallel(G):
    procs = [subprocess.Popen([os.path.join(HERE, "ex"), spec, str(G), ops, str(CORES), str(wi)],
                              stdout=subprocess.PIPE, text=True) for wi in range(CORES)]
    res = None
    for p in procs:
        out, _ = p.communicate()
        if "FOUND" in out and res is None:
            res = parse(out)
    return res


def cgp_run(G, secs):
    procs = [subprocess.Popen([os.path.join(HERE, "cgp"), spec, str(G), ops, str(seed), str(secs)],
                              stdout=subprocess.PIPE, text=True) for seed in range(1, CORES + 1)]
    res = None
    for p in procs:
        out, _ = p.communicate()
        if "FOUND" in out and res is None:
            res = parse(out)
    return res


decided = False
if kind == "rect":
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "rect.py"), str(a), str(b), str(M), str(s)],
                       capture_output=True, text=True, timeout=3000)
    print("rect.py:", r.stdout.strip().splitlines()[0] if r.stdout.strip() else r.stderr[-300:], flush=True)
    if r.stdout.startswith("FOUND"):
        found = parse(r.stdout); decided = True
    elif r.stdout.startswith("NONE"):
        exhausted_upto = s; decided = True
for G in ([] if decided else range(0, min(s, 7) + 1)):
    found = ex_parallel(G)
    if found: break
    exhausted_upto = G
    print("exhaustive: none with", G, flush=True)
if not found and not decided and s > 7:
    found = cgp_run(s, cgp_secs)
    if not found: print("random search: none at", s, flush=True)
if not found and not decided:
    for G in range(8, min(s, EX_MAX) + 1):
        found = ex_parallel(G)
        if found: break
        exhausted_upto = G
        print("exhaustive: none with", G, flush=True)

open(os.path.join(WORK, "last_exhausted"), "w").write(str(exhausted_upto))
if not found:
    print("RESULT none; exhaustive up to", exhausted_upto, "of", s)
    sys.exit(1)

gates, outw = found
wv = [int(x[::-1], 2) for x in ins]
for op, ij in gates:
    if op == "not": wv.append(~wv[ij[0]] & ((1 << len(pts)) - 1))
    elif op == "and": wv.append(wv[ij[0]] & wv[ij[1]])
    else: wv.append(wv[ij[0]] | wv[ij[1]])
assert len(gates) <= s and wv[outw] == int(tgt[::-1], 2), "found circuit does not check"
mod = g["module"]; name = mod
helpers = mod + ".Helpers"
body = ", ".join("⟨GateOp.%s, [%s]⟩" % (op, ", ".join(map(str, ins_))) for op, ins_ in gates)
pred = "PEqualNP.MetaComplexity.FanInTwo" if kind == "two" else "PEqualNP.MetaComplexity.Monotone2"
imports = "".join("import %s\n" % m for m in g.get("imports") or [])
if kind in ("two", "rectnot"):
    proof = ("  refine ⟨%s.witness, ?_, by decide, by decide +kernel⟩\n"
             "  simp [PEqualNP.MetaComplexity.FanInTwo, %s.witness]\n") % (helpers, helpers)
else:
    proof = ("  refine ⟨%s.witness, ?_, by decide, by decide +kernel⟩\n"
             "  simp [PEqualNP.MetaComplexity.Monotone2, %s.witness]\n") % (helpers, helpers)
text = (imports + "\nnamespace %s\n\nopen PEqualNP.CircuitLowerBounds\n\n"
        "def witness : Circuit :=\n  ⟨[%s], %d⟩\n\nend %s\n\n"
        "theorem %s : %s := by\n%s") % (helpers, body, outw, helpers, name, st, proof)
path = os.path.join(root, g["file"])
open(path, "w", encoding="utf-8", newline="\n").write(text)
print("RESULT found", len(gates), "gates; wrote", g["file"])
