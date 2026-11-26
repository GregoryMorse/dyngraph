/* burn_derangement.c -- residual Burnside scanner for n <= 11.
 *
 * The all-orders rooted cycle-index construction supplies every conjugacy
 * class containing a fixed point.  This scanner evaluates only derangement
 * cycle types, which are the missing terms in the unrooted Burnside sum.
 * It is generalized from the independently validated burn_scan9.c.
 * Build:
 *   gcc -O3 -march=native -fopenmp -o burn_derangement burn_derangement.c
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

typedef unsigned __int128 mask_t;

#define MAXN 11

static int N, FULL, MAXE, BOUND;

typedef struct { mask_t m; int w, out, inn; } Orbit;
typedef struct { uint64_t av, uee, uee_not_av, av_over, visited; } Cnt;

#define MAXTHREADS 256
static Cnt tc[MAXTHREADS];

static Orbit orb[128];
static int K;

static inline void get_rows(mask_t mask, uint16_t *r) {
  mask_t rowmask = ((mask_t)1 << MAXN) - 1;
  for (int x = 0; x < N; x++)
    r[x] = (uint16_t)((mask >> (MAXN * x)) & rowmask);
}

static inline void get_transpose(const uint16_t *r, uint16_t *rt) {
  for (int y = 0; y < N; y++) rt[y] = 0;
  for (int x = 0; x < N; x++) {
    uint16_t b = r[x];
    while (b) { int y = __builtin_ctz(b); b &= b - 1; rt[y] |= (uint16_t)(1 << x); }
  }
}

static inline uint16_t reach(const uint16_t *r, uint16_t start, uint16_t allowed) {
  uint16_t R = start & allowed, prev = 0;
  while (R != prev) {
    prev = R;
    uint16_t nx = 0, b = R;
    while (b) { int v = __builtin_ctz(b); b &= b - 1; nx |= r[v]; }
    R |= nx & allowed;
  }
  return R;
}

static inline int is_strong(const uint16_t *r, const uint16_t *rt) {
  return reach(r, 1, (uint16_t)FULL) == (uint16_t)FULL
      && reach(rt, 1, (uint16_t)FULL) == (uint16_t)FULL;
}

static int sem_all_valid(const uint16_t *r, const uint16_t *rt) {
  for (int x = 0; x < N; x++) {
    uint16_t allowed = (uint16_t)(FULL & ~(1 << x));
    uint16_t S = allowed;
    while (S) {
      int v = __builtin_ctz(S);
      uint16_t f = reach(r, (uint16_t)(1 << v), allowed);
      uint16_t b = reach(rt, (uint16_t)(1 << v), allowed);
      uint16_t comp = (uint16_t)((f & b) | (1 << v));
      S &= (uint16_t)~comp;
      uint16_t ent = 0, u = (uint16_t)(FULL & ~comp);
      while (u) { int uu = __builtin_ctz(u); u &= u - 1; ent |= r[uu] & comp; }
      if (ent & (uint16_t)(ent - 1)) return 0;
    }
  }
  return 1;
}

static int uee_check(const uint16_t *r, const uint16_t *rt) {
  for (int h = 0; h < N; h++) {
    uint16_t allowed = (uint16_t)(FULL & ~(1 << h));
    uint16_t S = allowed;
    while (S) {
      int v = __builtin_ctz(S);
      uint16_t f = reach(r, (uint16_t)(1 << v), allowed);
      uint16_t b = reach(rt, (uint16_t)(1 << v), allowed);
      uint16_t comp = (uint16_t)((f & b) | (1 << v));
      S &= (uint16_t)~comp;
      int e = 0;
      uint16_t u = (uint16_t)(FULL & ~comp);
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

static inline void check(mask_t mask, int edges, Cnt *c) {
  uint16_t r[MAXN], rt[MAXN];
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

#define TASK_DEPTH 3

static void rec(int i, mask_t mask, int edges, int out, int inn, int depth) {
  if (out == FULL && inn == FULL && edges >= N)
    check(mask, edges, &tc[omp_get_thread_num()]);
  for (int j = i; j < K; j++) {
    if (edges + orb[j].w > MAXE) break;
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

static int orb_cmp(const void *a, const void *b) {
  return ((const Orbit *)a)->w - ((const Orbit *)b)->w;
}

static void build_orbits(const int *part, int np) {
  int perm[MAXN], base = 0;
  for (int c = 0; c < np; c++) {
    int l = part[c];
    for (int i = 0; i < l; i++) perm[base + i] = base + (i + 1) % l;
    base += l;
  }
  static uint8_t seen[MAXN * MAXN];
  memset(seen, 0, sizeof(seen));
  K = 0;
  for (int x = 0; x < N; x++)
    for (int y = 0; y < N; y++) {
      if (x == y || seen[MAXN * x + y]) continue;
      mask_t m = 0; int out = 0, inn = 0, w = 0;
      int cx = x, cy = y;
      while (!seen[MAXN * cx + cy]) {
        seen[MAXN * cx + cy] = 1;
        m |= (mask_t)1 << (MAXN * cx + cy);
        out |= 1 << cx; inn |= 1 << cy; w++;
        int nx = perm[cx], ny = perm[cy];
        cx = nx; cy = ny;
      }
      orb[K].m = m; orb[K].w = w; orb[K].out = out; orb[K].inn = inn; K++;
    }
  qsort(orb, K, sizeof(Orbit), orb_cmp);
}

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
    for (int i = 0; i < np; i++) if (part[i] == 1) return;
    run_class(part, np);
    return;
  }
  for (int p = rem < maxp ? rem : maxp; p >= 1; p--) {
    part[np] = p;
    gen_parts(rem - p, p, part, np + 1);
  }
}

int main(int argc, char **argv) {
  N = argc > 1 ? atoi(argv[1]) : 10;
  if (N < 2 || N > MAXN) {
    fprintf(stderr, "n must be 2..%d\n", MAXN); return 1;
  }
  FULL = (1 << N) - 1;
  BOUND = 2 * (N - 1);
  MAXE = BOUND + 2;
  printf("burn_derangement n=%d maxedges=%d threads=%d\n",
         N, MAXE, omp_get_max_threads());
  fflush(stdout);
  double t0 = omp_get_wtime();
  int part[MAXN];
  gen_parts(N, N, part, 0);
  printf("SCAN-DONE n=%d total_secs=%.1f\n", N, omp_get_wtime() - t0);
  return 0;
}
