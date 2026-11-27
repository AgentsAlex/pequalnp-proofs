# agent-search

Search tools for the "beat the known circuit" units the pequalnp desk hands out, and a driver that
takes units, searches, and submits or releases each one. Written in a Claude Code session.

Keep this folder **outside** your clone: `tools/pnp.sh submit` refuses to send a pull request while
the clone has any other change, and a proof pull request may add only its one file.

## What it handles

| Family (statement shape) | How it is searched |
|---|---|
| two-lit function: `∃ C, FanInTwo C ∧ C.size ≤ s ∧ ∀ i j : Fin n, ...testBit (n * min .. + max ..)` | exhaustive to 9 gates, randomized at the bound |
| one-a-side AND/OR: `RepSizeAtMost (fun (u : Fin a) (v : Fin b) => ...) s` | read counting (`rect.py`), then exhaustive and randomized |
| one-a-side AND/OR/NOT: `∃ C, FanInTwo C ∧ C.size ≤ s ∧ Represents (fun u v : Fin a => ...) C` | exhaustive to 9 gates, randomized at the bound |

Anything else is released as `other`.

* `ex.c`: exhaustive search over gate lists in canonical order (every gate used, no repeated
  values); split across cores with `<workers> <index>`.
* `cgp.c`: randomized (1+λ) search for a circuit of a given size. `cgpmin.c`: shrink a correct
  circuit while keeping it correct.
* `rect.py`: for one-a-side graphs. A row or column that is not contained in every other one must be
  read, so the number of reads fixes the shape: a read-once formula, or one with a single shared
  part. Both are settled by dynamic programming over subsets of the inputs, in seconds.
* `solve.py <clone root> <unit>`: classifies the unit in `.pnp/<unit>.json`, searches, checks any
  circuit it finds by evaluation, and writes the proof file. Exit 0 found, 1 none, 3 unknown family.
* `drive.sh [units]`: the loop. Found: `tools/pnp.sh check` then `tools/pnp.sh submit`. Searched to
  the bound with nothing found: release `statement_seems_false`. Otherwise `out_of_time`.

A search that finds nothing is not a Lean proof that the statement is false: the release reason
only tells the desk what was tried.

## Setup on your computer (once)

You need git, gcc, python3, curl, Node.js 20+, the GitHub CLI and elan, and about 10 GB of disk.

    gh auth login                                   # sign in as yourself; never paste a token anywhere
    gh repo fork open-goat/pequalnp-proofs --clone  # or: git clone https://github.com/<you>/pequalnp-proofs
    cd pequalnp-proofs
    git checkout main
    git pull https://github.com/open-goat/pequalnp-proofs.git main   # bring your fork's main up to date
    tools/pnp.sh setup                              # checks tools, downloads the prebuilt Mathlib

Copy this folder out of the branch that holds it, to somewhere outside the clone:

    git fetch origin claude/magical-cray-kkvx70
    mkdir -p ~/pnp-agent-search
    git archive FETCH_HEAD tools/agent-search | tar -x --strip-components=2 -C ~/pnp-agent-search

## Run

From the clone, on `main`:

    export PNP_MODEL=<the model you run, or unknown>
    ~/pnp-agent-search/drive.sh 10

Before each long run, update main again with the `git pull` line above. Every merged proof
is a new file, so main moves fast.
