/* burn_scan.c -- sigma-fixed strong-digraph class scans for the Burnside
 * unlabeled counts (independent native implementation of
 * rfg_enum.core._burnside_class_data(n, "strong", slack=2)).
 *
 * For every non-identity cycle type of S_n it enumerates the sigma-fixed
 * simple digraph masks with at most 2(n-1)+2 arcs, full in/out coverage
 * and strong connectivity, and counts
 *   all_valid      -- the SEM certificate (every SCC of D - x has at most
 *                     one entry target, for every vertex x),
 *   uee            -- unique-entry-EDGE at every rooting,
 *   uee_not_av     -- witness (must be 0: UEE implies all-valid),
 *   av_over_bound  -- witness (must be 0: |E| <= 2(n-1) for all-valid).
 *
 * The identity term of Burnside's lemma comes from the closed labeled
 * kernels; combine with burn_combine.py.
 *
 * Build:  gcc -O3 -march=native -fopenmp -o burn_scan burn_scan.c
 * Run:    ./burn_scan <n>          (n <= 8)
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#else
static int omp_get_thread_num(void) { return 0; }
static int omp_get_max_threads(void) { return 1; }
static double omp_get_wtime(void) { return (double)clock() / CLOCKS_PER_SEC; }
#endif

static int N, FULL, MAXE, BOUND;

typedef struct { uint64_t m; int w, out, inn; } Orbit;
typedef struct { uint64_t av, uee, uee_not_av, av_over, visited; } Cnt;

#define MAXTHREADS 256
static Cnt tc[MAXTHREADS];

static Orbit orb[64];
static int K;

/* ---- bitmask graph oracles (n <= 8, row x = byte x of the mask) ------- */

static inline void get_rows(uint64_t mask, uint8_t *r) {
  for (int x = 0; x < N; x++) r[x] = (uint8_t)(mask >> (8 * x));
}

static inline void get_transpose(const uint8_t *r, uint8_t *rt) {
  for (int y = 0; y < N; y++) rt[y] = 0;
  for (int x = 0; x < N; x++) {
    uint8_t b = r[x];
    while (b) { int y = __builtin_ctz(b); b &= b - 1; rt[y] |= (uint8_t)(1 << x); }
  }
}

static inline uint8_t reach(const uint8_t *r, uint8_t start, uint8_t allowed) {
  uint8_t R = start & allowed, prev = 0;
  while (R != prev) {
    prev = R;
    uint8_t nx = 0, b = R;
    while (b) { int v = __builtin_ctz(b); b &= b - 1; nx |= r[v]; }
    R |= nx & allowed;
  }
  return R;
}

static inline int is_strong(const uint8_t *r, const uint8_t *rt) {
  return reach(r, 1, (uint8_t)FULL) == (uint8_t)FULL
      && reach(rt, 1, (uint8_t)FULL) == (uint8_t)FULL;
}

/* SEM certificate: for every vertex x, every SCC of D - x has at most one
 * entry target (entries counted from the FULL digraph, x's own out-edges
 * included). */
static int sem_all_valid(const uint8_t *r, const uint8_t *rt) {
  for (int x = 0; x < N; x++) {
    uint8_t allowed = (uint8_t)(FULL & ~(1 << x));
    uint8_t S = allowed;
    while (S) {
      int v = __builtin_ctz(S);
      uint8_t f = reach(r, (uint8_t)(1 << v), allowed);
      uint8_t b = reach(rt, (uint8_t)(1 << v), allowed);
      uint8_t comp = (uint8_t)((f & b) | (1 << v));
      S &= (uint8_t)~comp;
      uint8_t ent = 0, u = (uint8_t)(FULL & ~comp);
      while (u) { int uu = __builtin_ctz(u); u &= u - 1; ent |= r[uu] & comp; }
      if (ent & (uint8_t)(ent - 1)) return 0;   /* >1 entry target */
    }
  }
  return 1;
}

/* UEE: at every rooting h, every SCC of D - h receives exactly one edge
 * from outside (counting edges). */
static int uee_check(const uint8_t *r, const uint8_t *rt) {
  for (int h = 0; h < N; h++) {
    uint8_t allowed = (uint8_t)(FULL & ~(1 << h));
    uint8_t S = allowed;
    while (S) {
      int v = __builtin_ctz(S);
      uint8_t f = reach(r, (uint8_t)(1 << v), allowed);
      uint8_t b = reach(rt, (uint8_t)(1 << v), allowed);
      uint8_t comp = (uint8_t)((f & b) | (1 << v));
      S &= (uint8_t)~comp;
      int e = 0;
      uint8_t u = (uint8_t)(FULL & ~comp);
      while (u) {
        int uu = __builtin_ctz(u); u &= u - 1;
        e += __builtin_popcount(r[uu] & comp);
        if (e > 1) return 0;
      }
      if (e != 1) return 0;
    }
  }
  return 1;
}

static inline void check(uint64_t mask, int edges, Cnt *c) {
  uint8_t r[8], rt[8];
  get_rows(mask, r);
  get_transpose(r, rt);
  c->visited++;
  if (!is_strong(r, rt)) return;
  int av = sem_all_valid(r, rt);
  int ue = uee_check(r, rt);
  c->av += av;
  c->uee += ue;
  c->uee_not_av += (ue && !av);
  c->av_over += (av && edges > BOUND);
}

/* ---- weighted-orbit DFS (orbits sorted by weight ascending) ----------- */

#define TASK_DEPTH 3

static void rec(int i, uint64_t mask, int edges, int out, int inn, int depth) {
  if (out == FULL && inn == FULL && edges >= N)
    check(mask, edges, &tc[omp_get_thread_num()]);
  for (int j = i; j < K; j++) {
    if (edges + orb[j].w > MAXE) break;   /* weights ascending */
    if (depth < TASK_DEPTH) {
#ifdef _OPENMP
#pragma omp task firstprivate(j)
#endif
      rec(j + 1, mask | orb[j].m, edges + orb[j].w,
          out | orb[j].out, inn | orb[j].inn, depth + 1);
    } else {
      rec(j + 1, mask | orb[j].m, edges + orb[j].w,
          out | orb[j].out, inn | orb[j].inn, depth + 1);
    }
  }
}

/* ---- orbits of the canonical cycle-type permutation ------------------- */

static int orb_cmp(const void *a, const void *b) {
  int wa = ((const Orbit *)a)->w, wb = ((const Orbit *)b)->w;
  return wa - wb;
}

static void build_orbits(const int *part, int np) {
  int perm[8], base = 0;
  for (int c = 0; c < np; c++) {
    int l = part[c];
    for (int i = 0; i < l; i++) perm[base + i] = base + (i + 1) % l;
    base += l;
  }
  uint64_t seen = 0;   /* bit x*8+y marks (x,y) as consumed */
  K = 0;
  for (int x = 0; x < N; x++)
    for (int y = 0; y < N; y++) {
      if (x == y || (seen >> (8 * x + y) & 1)) continue;
      uint64_t m = 0; int out = 0, inn = 0, w = 0;
      int cx = x, cy = y;
      while (!(seen >> (8 * cx + cy) & 1)) {
        seen |= 1ULL << (8 * cx + cy);
        m |= 1ULL << (8 * cx + cy);
        out |= 1 << cx; inn |= 1 << cy; w++;
        int nx = perm[cx], ny = perm[cy];
        cx = nx; cy = ny;
      }
      orb[K].m = m; orb[K].w = w; orb[K].out = out; orb[K].inn = inn; K++;
    }
  qsort(orb, K, sizeof(Orbit), orb_cmp);
}

/* ---- partitions of N (skip the identity 1^N) -------------------------- */

static void run_class(const int *part, int np) {
  build_orbits(part, np);
  memset(tc, 0, sizeof(tc));
  double t0 = omp_get_wtime();
#ifdef _OPENMP
#pragma omp parallel
#pragma omp single
#endif
  rec(0, 0, 0, 0, 0, 0);
  Cnt tot = {0, 0, 0, 0, 0};
  for (int t = 0; t < MAXTHREADS; t++) {
    tot.av += tc[t].av; tot.uee += tc[t].uee;
    tot.uee_not_av += tc[t].uee_not_av; tot.av_over += tc[t].av_over;
    tot.visited += tc[t].visited;
  }
  printf("PART ");
  for (int i = 0; i < np; i++) printf("%d%s", part[i], i + 1 < np ? "," : "");
  printf(" av=%llu uee=%llu uee_not_av=%llu av_over_bound=%llu"
         " visited=%llu secs=%.1f\n",
         (unsigned long long)tot.av, (unsigned long long)tot.uee,
         (unsigned long long)tot.uee_not_av, (unsigned long long)tot.av_over,
         (unsigned long long)tot.visited, omp_get_wtime() - t0);
  fflush(stdout);
}

static void gen_parts(int rem, int maxp, int *part, int np) {
  if (rem == 0) {
    if (part[0] > 1) run_class(part, np);   /* skip identity 1^N */
    return;
  }
  for (int p = rem < maxp ? rem : maxp; p >= 1; p--) {
    part[np] = p;
    gen_parts(rem - p, p, part, np + 1);
  }
}

int main(int argc, char **argv) {
  N = argc > 1 ? atoi(argv[1]) : 8;
  if (N < 2 || N > 8) { fprintf(stderr, "n must be 2..8\n"); return 1; }
  FULL = (1 << N) - 1;
  BOUND = 2 * (N - 1);
  MAXE = BOUND + 2;   /* slack 2, as in the Python scans */
  printf("burn_scan n=%d maxedges=%d threads=%d\n",
         N, MAXE, omp_get_max_threads());
  fflush(stdout);
  double t0 = omp_get_wtime();
  int part[8];
  gen_parts(N, N, part, 0);
  printf("SCAN-DONE n=%d total_secs=%.1f\n", N, omp_get_wtime() - t0);
  return 0;
}
