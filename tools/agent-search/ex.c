// Exhaustive search for a fan-in-2 circuit (AND/OR, optionally NOT) of exactly G gates matching a
// target on the care points. Same spec format as cgp.c. Gates read distinct earlier wires; values
// never repeat; every gate must be used (reach the output). Output is the last gate.
// Usage: ex <spec> <G> <aon|ao> [<workers> <worker index>]  (workers split the search; run all of them)
#ifndef CANON
#define CANON 1
#endif
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
static int n, P, G, use_not;
static u128 w[64], T, CARE;
static int op_[64], a_[64], b_[64], uses[64];
static long long nodes; static int W = 1, WI = 0; static long long split;

static void show(int nw) {
  printf("FOUND %d gates, output wire %d\n", nw - n, nw - 1);
  for (int k = n; k < nw; k++) {
    if (op_[k] == 2) printf("  w%d = NOT(%d)\n", k, a_[k]);
    else printf("  w%d = %s(%d, %d)\n", k, op_[k] ? "OR" : "AND", a_[k], b_[k]);
  }
  fflush(stdout);
}

static int unused(int nw) { int u = 0; for (int k = n; k < nw; k++) if (!uses[k]) u++; return u; }

static int place(int nw, int op, int i, int j, int r, int u);

static int dfs(int nw) {
  nodes++;
  int k = nw - n, r = G - k, u = unused(nw);
  if (r == 1) {
    // the last gate reads every unused gate (at most two), and must equal T
    int U[3], nu = 0;
    for (int q = n; q < nw && nu < 3; q++) if (!uses[q]) U[nu++] = q;
    if (nu == 0 || nu > 2) return 0;
    if (nu == 2) {
      for (int op = 0; op < 2; op++) {
        u128 v = op ? (w[U[0]] | w[U[1]]) : (w[U[0]] & w[U[1]]);
        if (v == T) { w[nw] = v; op_[nw] = op; a_[nw] = U[0]; b_[nw] = U[1]; show(nw + 1); return 1; }
      }
      return 0;
    }
    int x = U[0];
    if (use_not && (~w[x] & CARE) == T) { w[nw] = T; op_[nw] = 2; a_[nw] = x; b_[nw] = x; show(nw + 1); return 1; }
    for (int y = 0; y < nw; y++) {
      if (y == x) continue;
      for (int op = 0; op < 2; op++) {
        u128 v = op ? (w[x] | w[y]) : (w[x] & w[y]);
        if (v == T) { w[nw] = v; op_[nw] = op; a_[nw] = y < x ? y : x; b_[nw] = y < x ? x : y; show(nw + 1); return 1; }
      }
    }
    return 0;
  }
  for (int j = 0; j < nw; j++) {
    if (use_not && place(nw, 2, j, j, r, u)) return 1;
    for (int i = 0; i < j; i++)
      for (int op = 0; op < 2; op++)
        if (place(nw, op, i, j, r, u)) return 1;
  }
  return 0;
}

static int place(int nw, int op, int i, int j, int r, int u) {
  int k = nw - n;
  // canonical order: reads the previous gate, or comes after it
  if (CANON && k > 0) {
    int p = nw - 1;
    if (!(i == p || j == p)) {
      int key = j * 4096 + i * 4 + op, pk = b_[p] * 4096 + a_[p] * 4 + op_[p];
      if (key <= pk) return 0;
    }
  }
  u128 v = op == 0 ? (w[i] & w[j]) : op == 1 ? (w[i] | w[j]) : (~w[i] & CARE);
  for (int q = 0; q < nw; q++) if (w[q] == v) return 0;
  int nu = u + 1 - (i >= n && !uses[i]) - (op != 2 && j >= n && !uses[j]);
  if (r == 1) {
    if (v != T || nu != 1) return 0;
  } else {
    if (v == T) return 0;
    if (nu > r) return 0; // r-1 gates left, each lowers the unused count by at most 1, end at 1
  }
  if (k == 1 && (split++ % W) != WI) return 0;
  w[nw] = v; op_[nw] = op; a_[nw] = i; b_[nw] = j; uses[nw] = 0;
  uses[i]++; if (op != 2) uses[j]++;
  int f = r == 1 ? (show(nw + 1), 1) : dfs(nw + 1);
  uses[i]--; if (op != 2) uses[j]--;
  return f;
}

int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  if (fscanf(f, "%d %d", &n, &P) != 2) return 2;
  char buf[256];
  for (int i = 0; i < n; i++) {
    if (fscanf(f, "%255s", buf) != 1) return 2;
    w[i] = 0; for (int p = 0; p < P; p++) if (buf[p] == '1') w[i] |= (u128)1 << p;
  }
  if (fscanf(f, "%255s", buf) != 1) return 2;
  T = 0; for (int p = 0; p < P; p++) if (buf[p] == '1') T |= (u128)1 << p;
  CARE = P == 128 ? ~(u128)0 : (((u128)1 << P) - 1);
  G = atoi(argv[2]); use_not = strchr(argv[3], 'n') != NULL;
  if (argc > 5) { W = atoi(argv[4]); WI = atoi(argv[5]); }
  for (int i = 0; i < n; i++) if (w[i] == T) { printf("FOUND input wire %d\n", i); return 0; }
  int ok = G > 0 && dfs(n);
  printf("%s with exactly %d gates; nodes %lld\n", ok ? "found" : "none", G, nodes);
  return !ok;
}
