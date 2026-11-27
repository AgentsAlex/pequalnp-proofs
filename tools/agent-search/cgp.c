// Randomized (1+lambda) evolutionary search for a small fan-in-2 circuit matching a truth table on
// a set of care points. Wire values are bitmasks over the care points.
// Usage: cgp <spec-file> <gates> <ops: 'aon' for AND/OR/NOT, 'ao' for AND/OR> <seed> <seconds>
// spec-file: first line "n P"; then n lines, each the P-bit input pattern of wire i as 0/1 chars;
// then one line, the P-bit target.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
static int n, P, G, use_not;
static u128 in[64], T, CARE;
typedef struct { int op, a, b; } Gate; // op 0 AND, 1 OR, 2 NOT(a)
typedef struct { Gate g[64]; int out; } Circ;

static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static int fitness(const Circ *c, u128 *outv) {
  u128 w[128];
  for (int i = 0; i < n; i++) w[i] = in[i];
  for (int k = 0; k < G; k++) {
    const Gate *g = &c->g[k];
    u128 x = w[g->a], y = w[g->b];
    w[n + k] = g->op == 0 ? (x & y) : g->op == 1 ? (x | y) : (~x & CARE);
  }
  u128 v = w[c->out];
  if (outv) *outv = v;
  u128 d = (v ^ T) & CARE;
  return __builtin_popcountll((uint64_t)d) + __builtin_popcountll((uint64_t)(d >> 64));
}

static void rand_gate(Circ *c, int k) {
  int lim = n + k;
  c->g[k].op = (int)(rnd() % (use_not ? 3 : 2));
  c->g[k].a = (int)(rnd() % lim);
  c->g[k].b = (int)(rnd() % lim);
}

static void mutate(Circ *c) {
  int m = 1 + (int)(rnd() % 3);
  for (int t = 0; t < m; t++) {
    int r = (int)(rnd() % (G + 1));
    if (r == G) { c->out = n + (int)(rnd() % G); continue; }
    int f = (int)(rnd() % 3), lim = n + r;
    if (f == 0) c->g[r].op = (int)(rnd() % (use_not ? 3 : 2));
    else if (f == 1) c->g[r].a = (int)(rnd() % lim);
    else c->g[r].b = (int)(rnd() % lim);
  }
}

int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  if (fscanf(f, "%d %d", &n, &P) != 2) return 2;
  char buf[256];
  for (int i = 0; i < n; i++) {
    if (fscanf(f, "%255s", buf) != 1) return 2;
    in[i] = 0; for (int p = 0; p < P; p++) if (buf[p] == '1') in[i] |= (u128)1 << p;
  }
  if (fscanf(f, "%255s", buf) != 1) return 2;
  T = 0; for (int p = 0; p < P; p++) if (buf[p] == '1') T |= (u128)1 << p;
  CARE = P == 128 ? ~(u128)0 : (((u128)1 << P) - 1);
  G = atoi(argv[2]); use_not = strchr(argv[3], 'n') != NULL;
  rs = 0x9E3779B97F4A7C15ull ^ (uint64_t)atoll(argv[4]) * 2654435761ull; if (!rs) rs = 1;
  double secs = atof(argv[5]);
  clock_t start = clock();
  long long restarts = 0;
  while ((double)(clock() - start) / CLOCKS_PER_SEC < secs) {
    Circ best; for (int k = 0; k < G; k++) rand_gate(&best, k); best.out = n + G - 1;
    int bf = fitness(&best, 0);
    restarts++;
    for (long it = 0; it < 200000; it++) {
      Circ kid = best; mutate(&kid);
      int kf = fitness(&kid, 0);
      if (kf <= bf) { best = kid; bf = kf; }
      if (bf == 0) {
        printf("FOUND gates=%d out=%d\n", G, best.out);
        for (int k = 0; k < G; k++) {
          const Gate *g = &best.g[k];
          if (g->op == 2) printf("  w%d = NOT(%d)\n", n + k, g->a);
          else printf("  w%d = %s(%d, %d)\n", n + k, g->op ? "OR" : "AND", g->a, g->b);
        }
        return 0;
      }
    }
  }
  printf("none found in %.0fs (%lld restarts)\n", secs, restarts);
  return 1;
}
