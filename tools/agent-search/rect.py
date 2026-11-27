# One-a-side graphs: decide "a monotone fan-in-2 circuit of at most s gates" by counting reads.
# If no row or column can be left unread (its pattern is not inside every other one's), every input
# is read, so with s gates: N inputs + (s - 1) non-output gates <= 2 s reads.
#   s <  N - 1 : impossible.
#   s == N - 1 : a read-once formula over all N inputs.
#   s == N     : a formula over all N inputs with one shared subformula (read twice).
# Prints "FOUND" with a gate list (same format as ex.c), "NONE <proof sketch>", or "UNDECIDED".
# Usage: python3 -I rect.py <a> <b> <mask> <s>
import sys

a, b, M, s = map(int, sys.argv[1:5])
P = a * b; FULL = (1 << P) - 1
A = [[(M >> (b * u + v)) & 1 for v in range(b)] for u in range(a)]
T = sum(1 << (b * u + v) for u in range(a) for v in range(b) if A[u][v])
inp = [sum(1 << (b * u + v) for v in range(b)) for u in range(a)] + \
      [sum(1 << (b * u + v) for u in range(a)) for v in range(b)]
N = a + b
rows = [{v for v in range(b) if A[u][v]} for u in range(a)]
cols = [{u for u in range(a) if A[u][v]} for v in range(b)]
droppable = [u for u in range(a) if all(rows[u] <= r for r in rows)] + \
            [a + v for v in range(b) if all(cols[v] <= c for c in cols)]
for i in range(N):
    if inp[i] == T:
        print("FOUND 0 gates, output wire %d" % i); sys.exit(0)
def dp(leaves):
    L = len(leaves)
    val = {1 << i: {leaves[i]: ('L', i)} for i in range(L)}
    for S in sorted(range(1, 1 << L), key=lambda x: bin(x).count('1')):
        if S in val: continue
        out = {}; low = S & -S; sub = (S - 1) & S
        while sub:
            if sub & low and S ^ sub:
                for x, ex in val[sub].items():
                    for y, ey in val[S ^ sub].items():
                        z = x & y
                        if z and z not in out: out[z] = ('and', ex, ey)
                        z = x | y
                        if z != FULL and z not in out: out[z] = ('or', ex, ey)
            sub = (sub - 1) & S
        val[S] = out
    return val


gates = []  # (op, [i, j]) ; gate k writes wire N + k


def emit(e, leafwire):
    if e[0] == 'L': return leafwire[e[1]]
    x = emit(e[1], leafwire); y = emit(e[2], leafwire)
    gates.append((e[0], [min(x, y), max(x, y)]))
    return N + len(gates) - 1


def report(outw):
    print("FOUND %d gates, output wire %d" % (len(gates), outw))
    for k, (op, ij) in enumerate(gates):
        print("  w%d = %s(%d, %d)" % (N + k, op.upper(), ij[0], ij[1]))
    sys.exit(0)


# Every input outside `droppable` is read. For each set R of droppable inputs left unread, k inputs
# are read, and a circuit of s' <= s gates needs k + s' - 1 <= 2 s' reads, so s' >= k - 1.
# Spare reads at the bound: s + 1 - k. 0 -> read-once over the read inputs; 1 -> read-once (s' = k - 1)
# or one shared part (s' = k); more -> this search cannot decide.
from itertools import combinations
undecided = []
for r in range(len(droppable) + 1):
    for R in combinations(droppable, r):
        read = [i for i in range(N) if i not in R]
        k = len(read); spare = s + 1 - k
        if spare < 0: continue
        if spare > 1: undecided.append(R); continue
        lv = [inp[i] for i in read]
        val = dp(lv)
        fullk = (1 << k) - 1
        if T in val[fullk]:
            report(emit(val[fullk][T], read))
        if spare == 1:
            for S0 in range(1, 1 << k):
                others = [read[i] for i in range(k) if not (S0 >> i) & 1]
                for gv, eg in val[S0].items():
                    leaves = [inp[i] for i in others] + [gv, gv]
                    v2 = dp(leaves)
                    full = (1 << len(leaves)) - 1
                    if T in v2[full]:
                        sub_read = [read[i] for i in range(k) if (S0 >> i) & 1]
                        gwire = emit(eg, read)
                        report(emit(v2[full][T], others + [gwire, gwire]))
if undecided:
    print("UNDECIDED: with unread inputs", undecided[:3], "the reads leave room for more sharing"); sys.exit(2)
print("NONE: rows/columns that may go unread:", droppable, "; for each choice the read count forces a "
      "read-once formula or one shared part, and none computes it")
sys.exit(1)
