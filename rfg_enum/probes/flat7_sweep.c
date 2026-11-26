/* Flat valid-set distribution sweep.
 *
 * Enumerates every FLAT STRONG digraph on N labeled vertices (entry h = 0,
 * D - 0 acyclic, strongly connected) exactly once, as (DAG A on {1..N-1},
 * S >= sources(A), R >= sinks(A)), and tallies FN[j] = # graphs whose set
 * of valid marks (vertices x != 0 with (D, x) reducible) has size j.
 *
 * Checks: sum_j FN[j] = FS(N), sum_j j*FN[j] = (N-1)*FL(N).
 *
 * Build: gcc -O3 -march=native -fopenmp flat7_sweep.c -o flat7_sweep
 * Run:   flat7_sweep <N>          (N = 5, 6 or 7)
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static int N;          /* total vertices incl. h = 0 */
static int D;          /* DAG vertices = N - 1        */
static int NPAIR;      /* D*(D-1) directed pairs      */
static int PI[64], PJ[64];

/* T1/T2 interval reducibility of (rows, n) rooted at root.
 * rows[v] = out-neighbor bitmask (no self-loops on input). */
static inline int reducible(const uint8_t *rows0, int n, int root)
{
    uint8_t r[8];
    memcpy(r, rows0, 8);
    unsigned alive = (1u << n) - 1u;
    for (;;) {
        /* build columns over alive */
        uint8_t col[8] = {0};
        unsigned a = alive;
        while (a) {
            int u = __builtin_ctz(a); a &= a - 1;
            unsigned m = r[u] & alive;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; col[w] |= 1u << u; }
        }
        /* find a T2 candidate: v != root with a single predecessor u != v */
        int merged = 0;
        unsigned scan = alive & ~(1u << root);
        while (scan) {
            int v = __builtin_ctz(scan); scan &= scan - 1;
            unsigned p = col[v] & ~(1u << v);      /* T1 implicit */
            if (p && (p & (p - 1)) == 0) {
                int u = __builtin_ctz(p);
                r[u] |= r[v];
                r[u] &= ~(1u << v);
                r[u] &= ~(1u << u);                 /* T1 on the merge */
                alive &= ~(1u << v);
                merged = 1;
                break;
            }
        }
        if (!merged) break;
    }
    return __builtin_popcount(alive) == 1;
}

int main(int argc, char **argv)
{
    N = (argc > 1) ? atoi(argv[1]) : 7;
    D = N - 1;
    NPAIR = 0;
    for (int i = 1; i <= D; i++)
        for (int j = 1; j <= D; j++)
            if (i != j) { PI[NPAIR] = i; PJ[NPAIR] = j; NPAIR++; }
    const int64_t TOT = 1LL << NPAIR;
    const unsigned FULLD = ((1u << D) - 1u) << 1;   /* bits 1..D */

    static int64_t FN[8];
    memset(FN, 0, sizeof FN);
    int64_t ndag = 0, nflat = 0;

#ifdef _OPENMP
#pragma omp parallel reduction(+:ndag) reduction(+:nflat)
#endif
    {
        int64_t fn[8] = {0};
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 65536)
#endif
        for (int64_t mask = 0; mask < TOT; mask++) {
            uint8_t A[8] = {0};
            {
                int64_t m = mask;
                while (m) {
                    int b = __builtin_ctzll(m); m &= m - 1;
                    A[PI[b]] |= 1u << PJ[b];
                }
            }
            /* acyclicity: sink peeling */
            unsigned alive = FULLD;
            for (;;) {
                unsigned snk = 0, a = alive;
                while (a) {
                    int v = __builtin_ctz(a); a &= a - 1;
                    if ((A[v] & alive) == 0) snk |= 1u << v;
                }
                if (!snk) break;
                alive &= ~snk;
            }
            if (alive) continue;            /* cyclic */
            ndag++;
            /* sources and sinks of A */
            unsigned snk = 0, src = 0;
            {
                uint8_t col[8] = {0};
                for (int u = 1; u <= D; u++) {
                    unsigned m = A[u];
                    while (m) { int w = __builtin_ctz(m); m &= m - 1; col[w] |= 1; }
                    /* col[w] just needs nonzero flag; redo properly: */
                }
                /* redo columns precisely */
                uint8_t cin[8] = {0};
                for (int u = 1; u <= D; u++) {
                    unsigned m = A[u];
                    while (m) { int w = __builtin_ctz(m); m &= m - 1; cin[w] = 1; }
                }
                for (int v = 1; v <= D; v++) {
                    if (!cin[v]) src |= 1u << v;
                    if ((A[v] & FULLD) == 0) snk |= 1u << v;
                }
                (void)col;
            }
            unsigned sfree = FULLD & ~src, rfree = FULLD & ~snk;
            /* iterate S = src | s2, R = snk | r2 */
            unsigned s2 = sfree;
            for (;;) {
                unsigned S = src | s2;
                unsigned r2 = rfree;
                for (;;) {
                    unsigned R = snk | r2;
                    uint8_t rows[8];
                    rows[0] = (uint8_t)S;
                    for (int v = 1; v <= D; v++)
                        rows[v] = (uint8_t)(A[v] | ((R >> v) & 1u));
                    int j = 0;
                    for (int x = 1; x <= D; x++)
                        if (reducible(rows, N, x)) j++;
                    fn[j]++;
                    nflat++;
                    if (!r2) break;
                    r2 = (r2 - 1) & rfree;
                }
                if (!s2) break;
                s2 = (s2 - 1) & sfree;
            }
        }
#ifdef _OPENMP
#pragma omp critical
#endif
        for (int j = 0; j < 8; j++) FN[j] += fn[j];
    }

    printf("N=%d dags=%lld flats=%lld\n", N, (long long)ndag, (long long)nflat);
    int64_t tot = 0; long double m1 = 0;
    for (int j = 0; j <= D; j++) {
        printf("FN[%d] = %lld\n", j, (long long)FN[j]);
        tot += FN[j]; m1 += (long double)j * FN[j];
    }
    printf("sum = %lld  (FS check)\n", (long long)tot);
    printf("sum j*FN = %.0Lf  = %d * FL  => FL = %.0Lf\n",
           m1, D, m1 / D);
    fflush(stdout);
    return 0;
}
