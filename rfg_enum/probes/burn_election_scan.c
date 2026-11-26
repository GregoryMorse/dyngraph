/* burn_election_scan.c -- native Burnside fixed-class scan for the four
 * unlabeled some/every-election sequences.
 *
 * The labeled identity term is supplied by the closed assembly recurrence.
 * For every nonidentity cycle type this program enumerates all invariant
 * simple digraphs and applies the exact two-colour SCC criterion:
 *   - every nonsource SCC has one entry target and is reducible there;
 *   - every source SCC has at least one / every vertex as a valid header.
 * Self-loops are free T1 cells and are added analytically by the combiner.
 *
 * Build: gcc -O3 -march=native -fopenmp -o burn_election_scan \
 *              burn_election_scan.c
 * Run:   OMP_NUM_THREADS=64 ./burn_election_scan 7   (n <= 8)
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#else
static int omp_get_max_threads(void) { return 1; }
static double omp_get_wtime(void) { return (double)clock() / CLOCKS_PER_SEC; }
#endif

static int N, FULL;
typedef struct { uint64_t mask; } Orbit;
static Orbit ORB[64];
static int K;

static inline void rows_of(uint64_t mask, uint8_t *rows) {
  for (int x = 0; x < N; x++)
    rows[x] = (uint8_t)((mask >> (8 * x)) & FULL);
}

static inline void transpose_of(const uint8_t *rows, uint8_t *tr) {
  memset(tr, 0, 8);
  for (int x = 0; x < N; x++) {
    uint8_t b = rows[x];
    while (b) {
      int y = __builtin_ctz((unsigned)b); b &= b - 1;
      tr[y] |= (uint8_t)(1 << x);
    }
  }
}

static inline uint8_t reach(const uint8_t *rows, uint8_t start,
                            uint8_t allowed) {
  uint8_t got = start & allowed, old = 0;
  while (got != old) {
    old = got;
    uint8_t add = 0, b = got;
    while (b) {
      int v = __builtin_ctz((unsigned)b); b &= b - 1;
      add |= rows[v];
    }
    got |= add & allowed;
  }
  return got;
}

/* Hecht--Ullman T1/T2 contraction, directly on a vertex subset. */
static int reducible_component(const uint8_t *rows, uint8_t comp, int root) {
  uint8_t pred[8] = {0}, succ[8] = {0};
  uint8_t b = comp;
  while (b) {
    int x = __builtin_ctz((unsigned)b); b &= b - 1;
    succ[x] = rows[x] & comp & (uint8_t)~(1 << x);
    uint8_t q = succ[x];
    while (q) {
      int y = __builtin_ctz((unsigned)q); q &= q - 1;
      pred[y] |= (uint8_t)(1 << x);
    }
  }
  uint8_t alive = comp;
  for (;;) {
    int changed = 0;
    uint8_t candidates = alive & (uint8_t)~(1 << root);
    while (candidates) {
      int v = __builtin_ctz((unsigned)candidates); candidates &= candidates - 1;
      uint8_t pv = pred[v] & alive;
      if (__builtin_popcount((unsigned)pv) != 1) continue;
      int p = __builtin_ctz((unsigned)pv);
      uint8_t vb = (uint8_t)(1 << v), pb = (uint8_t)(1 << p);
      succ[p] &= (uint8_t)~vb;
      uint8_t q = succ[v] & alive & (uint8_t)~vb;
      while (q) {
        int w = __builtin_ctz((unsigned)q); q &= q - 1;
        pred[w] &= (uint8_t)~vb;
        if (w != p) {
          succ[p] |= (uint8_t)(1 << w);
          pred[w] |= pb;
        }
      }
      alive &= (uint8_t)~vb;
      changed = 1;
      break;
    }
    if (!changed) break;
  }
  return alive == (uint8_t)(1 << root);
}

static inline void classify(uint64_t mask, uint64_t *some, uint64_t *every) {
  uint8_t rows[8], tr[8];
  rows_of(mask, rows); transpose_of(rows, tr);
  int ok_some = 1, ok_every = 1;
  uint8_t remaining = (uint8_t)FULL;
  while (remaining && (ok_some || ok_every)) {
    int v = __builtin_ctz((unsigned)remaining);
    uint8_t comp = reach(rows, (uint8_t)(1 << v), (uint8_t)FULL) &
                   reach(tr, (uint8_t)(1 << v), (uint8_t)FULL);
    remaining &= (uint8_t)~comp;
    uint8_t ent = 0, outside = (uint8_t)(FULL & ~comp);
    while (outside) {
      int u = __builtin_ctz((unsigned)outside); outside &= outside - 1;
      ent |= rows[u] & comp;
    }
    if (ent) {
      if (ent & (uint8_t)(ent - 1)) return;
      int root = __builtin_ctz((unsigned)ent);
      if (!reducible_component(rows, comp, root)) return;
    } else if (comp & (uint8_t)(comp - 1)) {
      int any = 0, all = 1;
      uint8_t roots = comp;
      while (roots) {
        int root = __builtin_ctz((unsigned)roots); roots &= roots - 1;
        int good = reducible_component(rows, comp, root);
        any |= good; all &= good;
      }
      ok_some &= any; ok_every &= all;
    }
  }
  *some += ok_some;
  *every += ok_every;
}

static void build_orbits(const int *part, int np) {
  int perm[8], base = 0;
  for (int c = 0; c < np; c++) {
    int len = part[c];
    for (int i = 0; i < len; i++) perm[base + i] = base + (i + 1) % len;
    base += len;
  }
  uint64_t seen = 0; K = 0;
  for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) {
    int bit = 8 * x + y;
    if (x == y || ((seen >> bit) & 1)) continue;
    uint64_t om = 0; int cx = x, cy = y;
    while (!((seen >> (8 * cx + cy)) & 1)) {
      seen |= 1ULL << (8 * cx + cy);
      om |= 1ULL << (8 * cx + cy);
      cx = perm[cx]; cy = perm[cy];
    }
    ORB[K++].mask = om;
  }
}

static void run_class(const int *part, int np) {
  build_orbits(part, np);
  int split = K < 12 ? K : 12;
  uint64_t chunks = 1ULL << split;
  uint64_t inner = 1ULL << (K - split);
  uint64_t some = 0, every = 0;
  double started = omp_get_wtime();
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic,1) reduction(+:some,every)
#endif
  for (uint64_t hi = 0; hi < chunks; hi++) {
    uint64_t mask = 0;
    for (int j = 0; j < split; j++)
      if ((hi >> j) & 1) mask |= ORB[j].mask;
    classify(mask, &some, &every);
    uint64_t gray = 0;
    for (uint64_t i = 1; i < inner; i++) {
      uint64_t next = i ^ (i >> 1);
      uint64_t changed = gray ^ next;
      int j = __builtin_ctzll(changed) + split;
      mask ^= ORB[j].mask;
      gray = next;
      classify(mask, &some, &every);
    }
  }
  printf("PART ");
  for (int i = 0; i < np; i++) printf("%d%s", part[i], i + 1 < np ? "," : "");
  printf(" some=%llu every=%llu visited=%llu orbits=%d secs=%.3f\n",
         (unsigned long long)some, (unsigned long long)every,
         (unsigned long long)(1ULL << K), K, omp_get_wtime() - started);
  fflush(stdout);
}

static void partitions(int rem, int maxpart, int *part, int np) {
  if (rem == 0) {
    if (part[0] > 1) run_class(part, np); /* skip identity 1^N */
    return;
  }
  for (int p = rem < maxpart ? rem : maxpart; p >= 1; p--) {
    part[np] = p;
    partitions(rem - p, p, part, np + 1);
  }
}

int main(int argc, char **argv) {
  N = argc > 1 ? atoi(argv[1]) : 7;
  if (N < 2 || N > 8) { fprintf(stderr, "n must be 2..8\n"); return 1; }
  FULL = (1 << N) - 1;
  printf("burn_election_scan n=%d threads=%d\n", N, omp_get_max_threads());
  fflush(stdout);
  double started = omp_get_wtime();
  int part[8]; partitions(N, N, part, 0);
  printf("SCAN-DONE n=%d total_secs=%.3f\n", N, omp_get_wtime() - started);
  return 0;
}
