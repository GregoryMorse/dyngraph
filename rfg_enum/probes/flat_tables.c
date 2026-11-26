/* Multi-marked level tables for the s-core TREE grammar.
 *
 * For each level size m (2..6) and configuration (J children, sigma
 * singleton marks), enumerate every flat strong digraph on m vertices
 * (entry 0; positions 1..sigma = marks, sigma+1..m-1-J = free singletons,
 * m-J..m-1 = child entries) and tally:
 *
 *  ROOT tables ("R m J s"): condition = reducible at every mark and every
 *    child entry; key = (t_1..t_J) = child out-degrees, slot-ordered.
 *
 *  NONROOT tables ("M m J s"): additionally a return vertex r (index m,
 *    out = {0}), in-edges from Rm subset of owned = {0..m-1-J} and g-bit
 *    edges child->r; skip Rm=0,g=0; condition = reducible at every mark and
 *    every child entry IN THE AUGMENTED graph; key = (q=|Rm|,
 *    (t_c, g_c)_slots) with t_c measured in the un-augmented level.
 *
 * Config limits for n <= 7 cores: nonroot m+J <= 6, root m+J <= 7 (m<=6).
 *
 * Output lines:  R m J s : t1,t2,... : count
 *                M m J s : q : t1,g1,t2,g2,... : count
 * Build: gcc -O3 -march=native -fopenmp flat_tables.c -o flat_tables
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static inline int reducible(const uint8_t *rows0, int n, int root)
{
    uint8_t r[8];
    memcpy(r, rows0, 8);
    unsigned alive = (1u << n) - 1u;
    for (;;) {
        uint8_t col[8] = {0};
        unsigned a = alive;
        while (a) {
            int u = __builtin_ctz(a); a &= a - 1;
            unsigned m = r[u] & alive;
            while (m) { int w = __builtin_ctz(m); m &= m - 1; col[w] |= 1u << u; }
        }
        int merged = 0;
        unsigned scan = alive & ~(1u << root);
        while (scan) {
            int v = __builtin_ctz(scan); scan &= scan - 1;
            unsigned p = col[v] & ~(1u << v);
            if (p && (p & (p - 1)) == 0) {
                int u = __builtin_ctz(p);
                r[u] |= r[v];
                r[u] &= ~(1u << v);
                r[u] &= ~(1u << u);
                alive &= ~(1u << v);
                merged = 1;
                break;
            }
        }
        if (!merged) break;
    }
    return __builtin_popcount(alive) == 1;
}

/* ------- tiny hash map: key(uint32) -> count(int64) ------- */
#define HCAP (1 << 18)
typedef struct { uint32_t key[HCAP]; int64_t val[HCAP]; uint8_t used[HCAP]; } Map;

static void map_add(Map *mp, uint32_t k, int64_t v)
{
    uint32_t h = (k * 2654435761u) & (HCAP - 1);
    for (;;) {
        if (!mp->used[h]) { mp->used[h] = 1; mp->key[h] = k; mp->val[h] = v; return; }
        if (mp->key[h] == k) { mp->val[h] += v; return; }
        h = (h + 1) & (HCAP - 1);
    }
}

/* configs */
typedef struct { int m, J, s, root; } Cfg;
static Cfg cfgs[256];
static int ncfg = 0;
static Map *maps;   /* one per cfg */

int main(void)
{
    for (int m = 2; m <= 6; m++)
        for (int J = 0; J <= m - 1 && J <= 5; J++)
            for (int s = 0; s + J <= m - 1 && s <= 5; s++) {
                if (m + J <= 7)              /* root table */
                    { cfgs[ncfg].m = m; cfgs[ncfg].J = J; cfgs[ncfg].s = s;
                      cfgs[ncfg].root = 1; ncfg++; }
                if (m + J <= 6)              /* nonroot table */
                    { cfgs[ncfg].m = m; cfgs[ncfg].J = J; cfgs[ncfg].s = s;
                      cfgs[ncfg].root = 0; ncfg++; }
            }
    maps = calloc(ncfg, sizeof(Map));

    for (int m = 2; m <= 6; m++) {
        int D = m - 1;
        int NPAIR = 0, PI[32], PJ[32];
        for (int i = 1; i <= D; i++)
            for (int j = 1; j <= D; j++)
                if (i != j) { PI[NPAIR] = i; PJ[NPAIR] = j; NPAIR++; }
        const int64_t TOT = 1LL << NPAIR;
        const unsigned FULLD = ((1u << D) - 1u) << 1;

        /* collect relevant cfgs for this m */
        int idx[64], nidx = 0;
        for (int c = 0; c < ncfg; c++) if (cfgs[c].m == m) idx[nidx++] = c;

#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            Map *loc = calloc(nidx, sizeof(Map));
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 16384)
#endif
            for (int64_t mask = 0; mask < TOT; mask++) {
                uint8_t A[8] = {0};
                {
                    int64_t mm = mask;
                    while (mm) {
                        int b = __builtin_ctzll(mm); mm &= mm - 1;
                        A[PI[b]] |= 1u << PJ[b];
                    }
                }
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
                if (alive) continue;
                unsigned src = 0, snkset = 0;
                {
                    uint8_t cin[8] = {0};
                    for (int u = 1; u <= D; u++) {
                        unsigned mm = A[u];
                        while (mm) { int w = __builtin_ctz(mm); mm &= mm - 1; cin[w] = 1; }
                    }
                    for (int v = 1; v <= D; v++) {
                        if (!cin[v]) src |= 1u << v;
                        if ((A[v] & FULLD) == 0) snkset |= 1u << v;
                    }
                }
                unsigned sfree = FULLD & ~src, rfree = FULLD & ~snkset;
                unsigned s2 = sfree;
                for (;;) {
                    unsigned S = src | s2;
                    unsigned r2 = rfree;
                    for (;;) {
                        unsigned R = snkset | r2;
                        uint8_t rows[8];
                        rows[0] = (uint8_t)S;
                        for (int v = 1; v <= D; v++)
                            rows[v] = (uint8_t)(A[v] | ((R >> v) & 1u));
                        /* per config */
                        for (int ci = 0; ci < nidx; ci++) {
                            Cfg cf = cfgs[idx[ci]];
                            int J = cf.J, sg = cf.s;
                            int nown = m - J;      /* owned incl. entry */
                            /* child slots at positions m-J..m-1 */
                            if (cf.root) {
                                int ok = 1;
                                for (int x = 1; x <= sg && ok; x++)
                                    ok = reducible(rows, m, x);
                                for (int c2 = m - J; c2 < m && ok; c2++)
                                    ok = reducible(rows, m, c2);
                                if (!ok) continue;
                                uint32_t key = 0;
                                for (int c2 = m - J; c2 < m; c2++)
                                    key = key * 8 + __builtin_popcount(rows[c2]);
                                map_add(&loc[ci], key, 1);
                            } else {
                                /* precompute t_c */
                                int tc[8];
                                for (int c2 = m - J; c2 < m; c2++)
                                    tc[c2 - (m - J)] = __builtin_popcount(rows[c2]);
                                for (unsigned Rm = 0; Rm < (1u << nown); Rm++) {
                                    for (unsigned gb = 0; gb < (1u << J); gb++) {
                                        if (!Rm && !gb) continue;
                                        uint8_t r8[8];
                                        memcpy(r8, rows, 8);
                                        r8[m] = 1;   /* r -> entry */
                                        unsigned t8 = Rm;
                                        while (t8) { int u = __builtin_ctz(t8); t8 &= t8 - 1;
                                                     r8[u] |= 1u << m; }
                                        for (int b = 0; b < J; b++)
                                            if (gb >> b & 1) r8[m - J + b] |= 1u << m;
                                        int ok = 1;
                                        for (int x = 1; x <= sg && ok; x++)
                                            ok = reducible(r8, m + 1, x);
                                        for (int c2 = m - J; c2 < m && ok; c2++)
                                            ok = reducible(r8, m + 1, c2);
                                        if (!ok) continue;
                                        uint32_t key = __builtin_popcount(Rm);
                                        for (int b = 0; b < J; b++)
                                            key = key * 16 + tc[b] * 2 + ((gb >> b) & 1);
                                        map_add(&loc[ci], key, 1);
                                    }
                                }
                            }
                        }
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
            for (int ci = 0; ci < nidx; ci++)
                for (int h = 0; h < HCAP; h++)
                    if (loc[ci].used[h])
                        map_add(&maps[idx[ci]], loc[ci].key[h], loc[ci].val[h]);
            free(loc);
        }
        fprintf(stderr, "m=%d done\n", m);
    }

    for (int c = 0; c < ncfg; c++) {
        Cfg cf = cfgs[c];
        for (int h = 0; h < HCAP; h++) {
            if (!maps[c].used[h]) continue;
            uint32_t key = maps[c].key[h];
            if (cf.root) {
                int t[8];
                for (int b = cf.J - 1; b >= 0; b--) { t[b] = key % 8; key /= 8; }
                printf("R %d %d %d :", cf.m, cf.J, cf.s);
                for (int b = 0; b < cf.J; b++) printf(" %d", t[b]);
                printf(" : %lld\n", (long long)maps[c].val[h]);
            } else {
                int tg[8];
                for (int b = cf.J - 1; b >= 0; b--) { tg[b] = key % 16; key /= 16; }
                int q = key;
                printf("M %d %d %d : %d :", cf.m, cf.J, cf.s, q);
                for (int b = 0; b < cf.J; b++)
                    printf(" %d %d", tg[b] / 2, tg[b] & 1);
                printf(" : %lld\n", (long long)maps[c].val[h]);
            }
        }
    }
    fflush(stdout);
    return 0;
}
