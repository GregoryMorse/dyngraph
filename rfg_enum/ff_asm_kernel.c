/* Focus-forest level-assembly kernel.
 * Nodes: cones 0..c-1 (out-degree exactly 1: another cone or EXIT),
 * frees c..c+ff-1 (edges to frees/cones + EXIT bit), root z (direct set),
 * virtual EXIT.  Conditions: free-DAG acyclic, f-map acyclic, every free
 * out-degree >= 1, every node reachable from the direct set avoiding each
 * single cone (and avoiding none), every em=0 cone f-targeted (portal rule).
 * Output: lines "d exitmask count" (d = |direct|, exitmask = cones with
 * f = EXIT), aggregated over everything else.
 *
 * With rflag = 1 the LAST free slot is the return vertex r: out-edges none
 * (single escape edge forced), other frees with no non-r out-edge get their
 * escape bit forced (F-strongness), output additionally keyed by
 * rin = #frees shooting r and rdir = direct bit on r.
 *
 * usage: asm_kernel c ff embits rflag
 * output lines: d exitmask rin rdir count
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int C, FF, EMB, RF, N;
static unsigned long long out[16][64][8][2]; /* [d][exitmask][rin][rdir] */

int main(int argc, char **argv) {
  C = atoi(argv[1]); FF = atoi(argv[2]); EMB = atoi(argv[3]);
  RF = argc > 4 ? atoi(argv[4]) : 0;
  N = C + FF;
  int rslot = RF ? FF - 1 : -1;    /* free-local index of r */
  /* free-free ordered pairs enumeration (r has no out-edges) */
  int pu[64], pv[64];
  int np = 0;
  for (int u = 0; u < FF; u++)
    for (int v = 0; v < FF; v++)
      if (u != v && u != rslot) { pu[np] = u; pv[np] = v; np++; }
  long long nfree = 1LL << np;
  int fmapmax = 1;
  for (int i = 0; i < C; i++) fmapmax *= (C - 1) + 1 + ((C-1)?0:0), fmapmax = fmapmax; /* recompute below */
  /* fmap encoding: each cone chooses among C options: indices 0..C-2 = other
     cones (skipping itself), C-1 = EXIT.  fmapmax = C^C. */
  fmapmax = 1;
  for (int i = 0; i < C; i++) fmapmax *= (C >= 1 ? C : 1);
  if (C == 0) fmapmax = 1;

  for (long long fe = 0; fe < nfree; fe++) {
    /* free adjacency among frees (node indices c..c+ff-1) */
    unsigned int fadj[8];
    memset(fadj, 0, sizeof fadj);
    for (int b = 0; b < np; b++)
      if ((fe >> b) & 1) fadj[pu[b]] |= 1u << pv[b];
    /* acyclicity of free-DAG: iterative sink removal */
    {
      unsigned int alive = (1u << FF) - 1;
      int progress = 1;
      while (alive && progress) {
        progress = 0;
        for (int u = 0; u < FF; u++)
          if ((alive >> u) & 1 && !(fadj[u] & alive)) {
            alive &= ~(1u << u); progress = 1;
          }
      }
      if (alive) continue;
    }
    int ncf = RF ? FF - 1 : FF;    /* frees that may have cross edges */
    long long ncross = 1LL << (ncf * C);
    for (long long cr = 0; cr < ncross; cr++) {
      /* full adjacency over N nodes: frees -> frees + cones */
      unsigned int adj[16];
      for (int i = 0; i < C; i++) adj[i] = 0;
      for (int u = 0; u < FF; u++) {
        unsigned int a = 0;
        /* free-free */
        unsigned int m = fadj[u];
        while (m) { int v = __builtin_ctz(m); m &= m - 1; a |= 1u << (C + v); }
        /* cross to cones (r has none) */
        if (u != rslot)
          a |= (unsigned int)((cr >> ((long long)u * C)) & ((1 << C) - 1));
        adj[C + u] = a;
      }
      for (int fm = 0; fm < fmapmax; fm++) {
        int fc = fm, ftgt[8];
        unsigned int exitmask = 0, targeted = 0;
        for (int i = 0; i < C; i++) {
          int o = fc % C; fc /= C;
          if (o == C - 1) { ftgt[i] = -1; exitmask |= 1u << i; }
          else {
            int t = o >= i ? o + 1 : o;   /* skip self */
            ftgt[i] = t; targeted |= 1u << t;
          }
        }
        /* f-map acyclicity on cones */
        {
          unsigned int alive = (1u << C) - 1;
          int progress = 1;
          while (alive && progress) {
            progress = 0;
            for (int i = 0; i < C; i++)
              if ((alive >> i) & 1 &&
                  (ftgt[i] < 0 || !((alive >> ftgt[i]) & 1))) {
                alive &= ~(1u << i); progress = 1;
              }
          }
          if (alive) continue;
        }
        /* portal rule: em=0 cones must be f-targeted */
        {
          unsigned int portals = ~(unsigned int)EMB & ((1u << C) - 1);
          if (portals & ~targeted) continue;
        }
        /* cone adjacency rows */
        unsigned int full[16];
        for (int i = 0; i < C; i++)
          full[i] = ftgt[i] >= 0 ? (1u << ftgt[i]) : 0;
        for (int u = 0; u < FF; u++) full[C + u] = adj[C + u];
        /* count exit-bit freedom: frees with some out-edge get x2;
           with r present, edges to r do not count (F-strongness) and
           r itself has its single escape edge forced */
        int freebits = 0, rin = 0;
        unsigned int rbit = rslot >= 0 ? (1u << (C + rslot)) : 0;
        for (int u = 0; u < FF; u++) {
          if (u == rslot) continue;
          if (full[C + u] & ~rbit) freebits++;
          if (full[C + u] & rbit) rin++;
        }
        unsigned long long exf = 1ULL << freebits;
        unsigned int allmask = (1u << N) - 1;
        /* sum over direct subsets */
        for (unsigned int dir = 0; dir <= allmask; dir++) {
          /* reachability from dir avoiding each cone (and none) */
          int ok = 1;
          for (int av = -1; av < C && ok; av++) {
            unsigned int avm = av < 0 ? 0 : (1u << av);
            unsigned int seen = dir & ~avm;
            for (;;) {
              unsigned int nxt = seen;
              unsigned int m = seen;
              while (m) {
                int x = __builtin_ctz(m); m &= m - 1;
                nxt |= full[x] & ~avm;
              }
              if (nxt == seen) break;
              seen = nxt;
            }
            if ((allmask & ~avm) & ~seen) ok = 0;
          }
          if (!ok) continue;
          int d = __builtin_popcount(dir);
          int rdir = rslot >= 0 ? (int)((dir >> (C + rslot)) & 1) : 0;
          out[d][exitmask][rin][rdir] += exf;
        }
      }
    }
  }
  for (int d = 0; d <= N; d++)
    for (unsigned int em = 0; em < (1u << C); em++)
      for (int ri = 0; ri < 8; ri++)
        for (int rd = 0; rd < 2; rd++)
          if (out[d][em][ri][rd])
            printf("%d %u %d %d %llu\n", d, em, ri, rd, out[d][em][ri][rd]);
  return 0;
}
