// Size-minimizing evolutionary search: start from a correct circuit, keep it correct, shrink the
// number of active gates (those the output depends on). Neutral moves are accepted.
// Usage: cgpmin <spec> <aon|ao> <seed> <seconds> <target> <slots> < start-circuit
// start-circuit lines: "AND i j" / "OR i j" / "NOT i", then "OUT w".
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;
static int n, P, G, use_not;
static u128 in[64], T, CARE;
typedef struct { int op, a, b; } Gate;
typedef struct { Gate g[128]; int out; } Circ;
static uint64_t rs;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static int errors(const Circ *c) {
  u128 w[200];
  for (int i = 0; i < n; i++) w[i] = in[i];
  for (int k = 0; k < G; k++) {
    const Gate *g = &c->g[k]; u128 x = w[g->a], y = w[g->b];
    w[n + k] = g->op == 0 ? (x & y) : g->op == 1 ? (x | y) : (~x & CARE);
  }
  u128 d = (w[c->out] ^ T) & CARE;
  return __builtin_popcountll((uint64_t)d) + __builtin_popcountll((uint64_t)(d >> 64));
}
static int active(const Circ *c) {
  char act[200] = {0}; act[c->out] = 1; int cnt = 0;
  for (int k = G - 1; k >= 0; k--) if (act[n + k]) {
    cnt++; act[c->g[k].a] = 1; if (c->g[k].op != 2) act[c->g[k].b] = 1;
  }
  return cnt;
}
static void mutate(Circ *c) {
  int m = 1 + (int)(rnd() % 4);
  for (int t = 0; t < m; t++) {
    int r = (int)(rnd() % (G + 1));
    if (r == G) { c->out = n + (int)(rnd() % G); continue; }
    int f = (int)(rnd() % 3), lim = n + r;
    if (f == 0) c->g[r].op = (int)(rnd() % (use_not ? 3 : 2));
    else if (f == 1) c->g[r].a = (int)(rnd() % lim);
    else c->g[r].b = (int)(rnd() % lim);
  }
}
static void print_active(const Circ *c) {
  char act[200] = {0}; act[c->out] = 1;
  for (int k = G - 1; k >= 0; k--) if (act[n + k]) { act[c->g[k].a] = 1; if (c->g[k].op != 2) act[c->g[k].b] = 1; }
  int map[200]; for (int i = 0; i < n; i++) map[i] = i;
  int nx = n;
  for (int k = 0; k < G; k++) if (act[n + k]) map[n + k] = nx++;
  printf("FOUND gates=%d out=%d\n", nx - n, map[c->out]);
  for (int k = 0; k < G; k++) if (act[n + k]) {
    const Gate *g = &c->g[k];
    if (g->op == 2) printf("  w%d = NOT(%d)\n", map[n + k], map[g->a]);
    else { int x = map[g->a], y = map[g->b]; printf("  w%d = %s(%d, %d)\n", map[n + k], g->op ? "OR" : "AND", x < y ? x : y, x < y ? y : x); }
  }
  fflush(stdout);
}

int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  if (fscanf(f, "%d %d", &n, &P) != 2) return 2;
  char buf[256];
  for (int i = 0; i < n; i++) { if (fscanf(f, "%255s", buf) != 1) return 2; in[i] = 0; for (int p = 0; p < P; p++) if (buf[p] == '1') in[i] |= (u128)1 << p; }
  if (fscanf(f, "%255s", buf) != 1) return 2;
  T = 0; for (int p = 0; p < P; p++) if (buf[p] == '1') T |= (u128)1 << p;
  CARE = P == 128 ? ~(u128)0 : (((u128)1 << P) - 1);
  use_not = strchr(argv[2], 'n') != NULL;
  rs = 0x9E3779B97F4A7C15ull ^ (uint64_t)atoll(argv[3]) * 2654435761ull;
  double secs = atof(argv[4]); int target = atoi(argv[5]); int slots = atoi(argv[6]);
  Circ c; memset(&c, 0, sizeof c); G = 0;
  char op[16]; int x, y;
  while (scanf("%15s", op) == 1) {
    if (!strcmp(op, "OUT")) { if (scanf("%d", &c.out) != 1) return 2; break; }
    if (!strcmp(op, "NOT")) { if (scanf("%d", &x) != 1) return 2; c.g[G++] = (Gate){2, x, x}; }
    else { if (scanf("%d %d", &x, &y) != 2) return 2; c.g[G++] = (Gate){!strcmp(op, "OR"), x, y}; }
  }
  // pad with spare slots after the start circuit (they start inactive)
  while (G < slots) { c.g[G] = (Gate){1, 0, 0}; G++; }
  if (errors(&c)) { printf("start circuit is wrong (%d errors)\n", errors(&c)); return 2; }
  int best = active(&c);
  fprintf(stderr, "start active %d\n", best);
  clock_t st = clock(); long long it = 0;
  while ((double)(clock() - st) / CLOCKS_PER_SEC < secs) {
    for (int z = 0; z < 100000; z++, it++) {
      Circ kid = c; mutate(&kid);
      if (errors(&kid)) continue;
      int a = active(&kid);
      if (a <= best) {
        if (a < best) { fprintf(stderr, "active %d after %lld\n", a, it); }
        c = kid; best = a;
        if (best <= target) { print_active(&c); return 0; }
      }
    }
  }
  printf("best %d (target %d not reached)\n", best, target);
  print_active(&c);
  return 1;
}
