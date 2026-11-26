"""Check every invariant of lnf/formal/DFS_DELETION_PROOF.md at every atomic step of the ITERATIVE
dfs.py deletion code (do_dec_remove_edge_dfs -> delHybridDFS), against the oracle walk W.

Usage: python oracle_walk_invariants.py SEEDS NMIN NMAX DENSITY STEPS
Random graphs, random interleaved insertions (do_inc_add_edge_dfs) and deletions; for every TREE-edge
deletion the hooks check GI1-GI11, ST, LI, CS, KEY (candidate classes a/b/c and their lev values) and the
final equality with W.  Counters named VIOL_* must be absent.
"""
import sys, random, types, collections, os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, REPO); sys.path.insert(0, HERE)
sys.setrecursionlimit(100000)
import dfs as D0
from oracle_walk import Walk, RHO

SRC = open(os.path.join(REPO, 'dfs.py')).read()


def rep(src, a, b, count=1):
    assert src.count(a) == count, (a, src.count(a))
    return src.replace(a, b)


src = SRC
src = rep(src, '      if f["iter"] is None:\n        visited.add(u)\n',
          '      if f["iter"] is None:\n        H.pre(u, ts, f, stack)\n        visited.add(u)\n')
src = rep(src, '      try:\n        v = next(f["iter"])\n      except StopIteration:\n',
          '      H.loop(u, ts, f, stack)\n      try:\n        v = next(f["iter"])\n      except StopIteration:\n        H.preexit(u, ts, f, stack)\n')
src = rep(src, '          ci[0] = ts\n        finished_trigger, finished_r',
          '          ci[0] = ts\n        H.post(u, ts, f, stack)\n        finished_trigger, finished_r')
src = rep(src, '            f["trigger"], f["r"] = locateNextTrigger(child, f["r"])',
          '            H.ts = ts; f["trigger"], f["r"] = locateNextTrigger(child, f["r"])')
src = rep(src, '        if child == f["trigger"]:\n', '        H.chk_trig(f, child, ts)\n        if child == f["trigger"]:\n')
src = rep(src, '  def locateNextTrigger(trigger, r):\n', '  def locateNextTrigger(trigger, r):\n    _ot = trigger\n')
src = rep(src, '    v = dfs_revint[ev - 1]\n',
          '    v = dfs_revint[ev - 1]\n    H.key(ev, p, trigger, v, _ot, r, localEarliestVisitTime)\n')
src = rep(src, '    r = dfs_tree.lca(x if r is None else r, p)\n    return trigger, r\n',
          '    r = dfs_tree.lca(x if r is None else r, p)\n    H.afterkey(trigger, r)\n    return trigger, r\n')
src = rep(src, '  ts = ci[0]\n  trigger, r = locateNextTrigger(trigger, r)\n',
          '  ts = ci[0]\n  H.setup(vc, ci, visited, dfs_tree, dfs_int, dfs_revint, succ, x, y)\n  H.ts = ts\n  trigger, r = locateNextTrigger(trigger, r)\n')
M = types.ModuleType('Dp')
M.__dict__['graph'] = D0.graph
M.__dict__['cfg'] = D0.cfg


class Hooks:
    def __init__(self):
        self.cnt = collections.Counter(); self.active = False; self.ex = {}

    def bad(self, name, info=None):
        self.cnt['VIOL_' + name] += 1
        if name not in self.ex:
            self.ex[name] = info

    def ok(self, name):
        self.cnt[name] += 1

    def arm(self, W, old, oldkids, oldpred, oldrev, C):
        self.W, self.old, self.oldkids, self.oldpred, self.oldrev, self.C = W, old, oldkids, oldpred, oldrev, C
        self.active = True; self.hung_pending = None; self.parents_hung = []; self.passes = 0; self.stack = []

    def setup(self, vc, ci, visited, t, I, rev, succ, x, y):
        self.vc, self.ci, self.vis, self.t, self.I, self.rev, self.succ, self.x, self.y = vc, ci, visited, t, I, rev, succ, x, y

    def isP(self, v):
        return v not in self.C

    def anc_old(self, a_, b_):
        while b_ is not None:
            if b_ == a_:
                return True
            b_ = self.oldpred.get(b_)
        return False

    def lca_old(self, u, v):
        path = set(); w = v
        while w is not None:
            path.add(w); w = self.oldpred.get(w)
        while u not in path:
            u = self.oldpred[u]
        return u

    def kidsS(self, u):
        return list(self.t.root_succ) if u == RHO else list(self.t.succ[u])

    def GI(self, tau, f, where):
        W, old, C = self.W, self.old, self.C
        c0, c1 = W.c0, W.c1
        for w in old:
            done = False
            for k in (0, 1):
                exp = W.I[w][k] if W.I[w][k] < tau else old[w][k]
                if self.I[w][k] != exp:
                    self.bad('GI1_stamps', (where, w, k, tau, self.I[w][k], exp)); done = True; break
            if done:
                break
        for i in range(c0, tau):
            if self.rev.get(i) != W.at[i]:
                self.bad('GI2_rev_new', (where, i)); break
        for i in range(tau, W.I[RHO][1] + 1):
            if self.rev.get(i) != self.oldrev.get(i):
                self.bad('GI2_rev_old', (where, i, tau)); break
        if set(self.vc) != {z for z in C if W.pre(z) >= tau}:
            self.bad('GI3_vc', (where, tau))
        for w in old:
            if w != RHO and self.isP(w) and self.t.pred[w] != self.oldpred[w]:
                self.bad('GI4_Ppred', (where, w)); break
        trig = f['trigger'] if f is not None else self.hung_pending
        pending = trig if (trig is not None and trig in self.vc) else None
        hung = {z for z in W.roots if W.pre(z) < tau} | ({pending} if pending is not None else set())
        for u in old:
            if u == RHO or self.isP(u):
                exp = [v for v in W.kids.get(u, []) if self.isP(v) or v in hung]
                if self.kidsS(u) != exp:
                    self.bad('GI5_Plists', (where, u, self.kidsS(u), exp, tau)); break
        for z in C:
            ks = self.kidsS(z)
            if W.pre(z) < tau:
                if self.t.pred[z] != W.par[z]:
                    self.bad('GI6_Cpred', (where, z)); break
                vis_part = [w for w in ks if W.pre(w) < tau]
                if vis_part != [w for w in W.kids[z] if W.pre(w) < tau]:
                    self.bad('GI6_Cvisitedkids', (where, z, ks)); break
            for w in ks:
                if W.pre(w) >= tau and not (w in self.oldkids.get(z, []) and w in C) and not (W.pre(w) == tau and W.par[w] == z):
                    self.bad('GI6_Cstale', (where, z, w)); break
        exits = [W.post(w) for w in old if c0 <= W.post(w) < tau]
        exp_ci0 = (max(exits) + 1) if exits else c0
        if self.ci[0] != exp_ci0:
            self.bad('GI7_ci0', (where, self.ci[0], exp_ci0, tau))
        if not (self.ci[1] is None or self.ci[1] == c1):
            self.bad('GI7_ci1val', (where, self.ci[1], c1))
        if tau <= c1 and self.ci[1] is not None:
            self.bad('GI7_ci1early', (where,))
        if f is not None and f['r'] is not None and self.parents_hung:
            exp_r = self.x
            for p in self.parents_hung:
                exp_r = self.lca_old(exp_r, p)
            if f['r'] != exp_r:
                self.bad('GI8_r', (where, f['r'], exp_r))
            if pending is not None and not self.anc_old(f['r'], W.par[pending]):
                self.bad('GI8_pending_under_r', (where,))
        if pending is not None:
            if W.pre(pending) != min(W.pre(z) for z in self.vc):
                self.bad('GI9_pending_is_next', (where,))
        if trig is not None and pending is None and where != 'afterkey':
            last = max((z for z in W.roots if W.pre(z) < tau), key=lambda z: W.pre(z), default=None)
            if trig != last: self.bad('GI9_trig_is_current_block', (where, trig, last))
        Cact = [z for z in C if W.pre(z) < tau <= W.post(z)]
        if self.vc and not Cact and self.parents_hung and pending is None and where in ('loop','pre'):
            self.bad('GI9_pending_exists', (where, tau))
        self.ok('GI_checked')

    def pre(self, u, ts, f, stack):
        if not self.active:
            return
        self.stack = stack
        if len(stack) == 1: self.passes += 1
        W = self.W
        if u in self.vis:
            self.bad('FRESH', (u, ts))
        if W.pre(u) == ts:
            self.ok('CALL_fresh')
        elif (u == RHO or self.isP(u)) and W.pre(u) < W.c0 <= ts <= W.post(u):
            self.ok('CALL_resume')
        else:
            self.bad('CALLPRE', (u, ts, W.I[u]))
        self.stackcheck(ts, stack, 'pre')
        self.GI(ts, f, 'pre')

    def loop(self, u, ts, f, stack):
        if not self.active:
            return
        self.stack = stack
        W = self.W; it = f['iter']
        try:
            red = it.__reduce__()
            lst, i = red[1][0], red[2]
        except Exception:
            self.ok('LOOP_generator_skip'); return
        if not f['in_vc']:
            for j in range(min(i, len(lst))):
                v = lst[j]
                if not (W.post(v) < ts or (self.ci[1] is not None and W.post(v) > W.c1)):
                    self.bad('LOOP_prefix', (u, j, v, ts)); break
            if self.ci[1] is not None:
                for j in range(i, len(lst)):
                    v = lst[j]
                    if W.post(v) < ts or W.post(v) > W.c1 and W.pre(v) < ts: continue
                    if W.pre(v) >= ts: self.ok('LOOP_next_after_window_future')
                    else: self.bad('LOOP_next_after_window', (u, j, v, ts))
                    break
            if self.ci[1] is None:
                for j in range(i, len(lst)):
                    v = lst[j]
                    if W.post(v) < ts:
                        continue
                    if W.pre(v) < ts or W.pre(v) == ts:
                        self.ok('LOOP_next_ok')
                    else:
                        self.bad('LOOP_next', (u, j, v, ts, W.I[v]))
                    break
        else:
            for z in lst[:i]:
                if z in self.C and W.pre(z) >= ts:
                    self.bad('LOOP_graph_prefix', (u, z)); break
        self.ok('LOOP_checked')
        self.stackcheck(ts, stack, 'loop')
        self.GI(ts, f, 'loop')

    def wstack(self, tau):
        W = self.W
        act = [w for w in W.I if W.pre(w) < tau <= W.post(w)] if self.ci[1] is None else [w for w in W.I if W.pre(w) < W.c1 + 1 <= W.post(w)]
        return sorted(act, key=lambda w: W.pre(w))
    def stackcheck(self, ts, stack, where):
        if not stack: return
        r = stack[0]['u']
        ws = self.wstack(ts)
        if r not in ws:
            self.bad('STACK_root_not_active', (where, r)); return
        ws = ws[ws.index(r):]
        sv = [fr['u'] for fr in stack]
        if where == 'pre':
            # the frame being entered is on top; fresh entries are not yet W-active at ts
            if self.W.pre(sv[-1]) == ts: sv = sv[:-1]
        if sv != ws[:len(sv)]: self.bad('STACK_prefix', (where, sv, ws))
        else: self.ok('STACK_ok')
    def chk_trig(self, f, child, ts):
        if not self.active: return
        if f['in_vc']:
            if child == f['trigger']: self.bad('GRAPH_dcheck_fires', (f['u'], child))
            else: self.ok('GRAPH_dcheck_vacuous')
    def preexit(self, u, ts, f, stack):
        if not self.active:
            return
        W = self.W
        if W.post(u) <= W.c1:
            if W.post(u) != ts:
                self.bad('EXIT_time', (u, ts, W.post(u)))
            else:
                self.ok('EXIT_in_window')
        else:
            if ts != W.c1 + 1:
                self.bad('EXIT_after_window', (u, ts, W.c1))
            else:
                self.ok('EXIT_after_window')

    def post(self, u, ts, f, stack):
        if not self.active:
            return
        self.GI(ts, f, 'post')

    def key(self, ev, p, t, v, ot, r, lev):
        if not self.active:
            return
        W, old = self.W, self.old; tau = self.ts; c0, by = W.c0, W.by
        if ev < tau:
            self.bad('K1_ev_ge_ts', (ev, tau))
        if t != min(self.vc, key=lambda z: W.pre(z)):
            self.bad('KEY_trigger_next', (t,))
        if p != W.par[t]:
            self.bad('KEY_parent', (p, W.par[t]))
        prev_par = W.par[ot] if ot is not None else self.x
        cands = set()
        for z in self.vc:
            for q in [RHO] + list(self.preds[z]):
                if q not in self.vc:
                    cands.add(q)
        tgt = self.y if ot is None else ot
        def levS(q):
            ks = self.kidsS(q)
            m = max([self.I[c][1] for c in ks if self.I[c][0] <= self.I[tgt][0]], default=self.I[q][0])
            return max(self.I[q][0] + 1, m + 1)
        for q in cands:
            if q in self.C:
                self.bad('CAND_inC', (q,)); continue
            L = levS(q)
            if q == prev_par and W.pre(q) < tau:
                exp = tau; typ = 'a'
            elif old[q][0] < c0:
                if not self.anc_old(q, self.y):
                    self.bad('CAND_b_not_anc', (q,)); continue
                ck = [c for c in self.oldkids.get(q, []) if self.anc_old(c, self.y)]
                if len(ck) != 1:
                    self.bad('CAND_b_pathkid', (q, ck)); continue
                exp = old[ck[0]][1] + 1; typ = 'b'
            elif old[q][0] > by and W.pre(q) >= tau:
                exp = old[q][0] + 1; typ = 'c'
            else:
                self.bad('CAND_unclassified', (q, old[q], W.I[q], tau)); continue
            if L != exp:
                self.bad('LEV_' + typ, (q, L, exp, tau))
            else:
                self.ok('LEV_' + typ)
        hung = {z for z in W.roots if W.pre(z) < tau}
        seq = [w for w in W.kids[p] if self.isP(w) or w in hung or w == t]
        k = seq.index(t)
        exp_v = p if k == 0 else seq[k - 1]
        if v != exp_v:
            self.bad('KEY_anchor', (v, exp_v))
        else:
            self.ok('KEY_ok')
        self.parents_hung.append(p)
        self.cur = None
        for fr in self.stack:
            if fr['u'] == p and not fr['in_vc']:
                try: self.cur = fr['iter'].__reduce__()[2]
                except Exception: self.cur = None
        self.keyp = p

    def afterkey(self, t, r):
        if not self.active:
            return
        if self.cur is not None:
            if self.kidsS(self.keyp)[self.cur] == t: self.ok('INSERT_at_cursor')
            else: self.bad('INSERT_at_cursor', (self.keyp, self.cur, self.kidsS(self.keyp), t))
        self.hung_pending = t
        f = {'trigger': t, 'r': r}
        self.GI(self.ts, f, 'afterkey')


H = Hooks()
M.__dict__['H'] = H
exec(compile(src, 'dfs_probe', 'exec'), M.__dict__)


def static_checks(W, old, oldkids, C, H):
    c0, by = W.c0, W.by; nC = 2 * len(C)
    cnt = 0; prevO = -1
    for i, (v, k) in enumerate(W.ev):
        tW = i + 1
        if v in C:
            cnt += 1; continue
        tO = old[v][k]
        if tO < c0:
            if tW != tO:
                H.bad('TI_before', (v, k))
        else:
            if tW != tO - nC + cnt:
                H.bad('TI_after', (v, k, tW, tO, cnt))
        if tO <= prevO:
            H.bad('P_order', (v, k))
        prevO = tO
    for q in list(oldkids.keys()):
        if q in C:
            continue
        ks = W.kids.get(q, [])
        Pk = [c for c in ks if c not in C]
        if Pk != [c for c in sorted(oldkids[q], key=lambda c: old[c][0]) if c != W.y]:
            H.bad('RF2_Pkids', (q,))
        Bk = [c for c in ks if c in C]
        if Bk != sorted(Bk, key=lambda c: old[c][0]):
            H.bad('RF4_blocks_sorted', (q,))
        pos = [0 if (c not in C and old[c][0] < c0) else (1 if c in C else 2) for c in ks]
        if pos != sorted(pos):
            H.bad('RF4_group_position', (q, pos))
    H.ok('static_checked')


def run(seeds, nmin, nmax, dens, steps, pins=0.3, seed0=0):
    for seed in range(seed0, seed0 + seeds):
        rnd = random.Random(seed); n = rnd.randint(nmin, nmax)
        succ = {v: [] for v in range(1, n + 1)}
        for _ in range(rnd.randint(1, dens * n)):
            a_, b_ = rnd.randint(1, n), rnd.randint(1, n)
            if b_ not in succ[a_]:
                succ[a_].append(b_)
        t, I, rev = M.do_dfs([], {v: list(s) for v, s in succ.items()})
        pred = {v: set() for v in succ}
        for a_ in succ:
            for b_ in succ[a_]:
                pred[b_].add(a_)
        for step in range(steps):
            if rnd.random() < pins:
                a_, b_ = rnd.randint(1, n), rnd.randint(1, n)
                if b_ in succ[a_]:
                    continue
                succ[a_].append(b_); pred[b_].add(a_); H.active = False
                M.do_inc_add_edge_dfs(succ, t, I, rev, a_, b_); continue
            es = [(a_, b_) for a_ in succ for b_ in succ[a_]]
            if not es:
                break
            x, y = rnd.choice(es); istree = t.pred[y] == x
            old = {k: list(v) for k, v in I.items()}
            oldkids = {u: list(t.succ[u]) for u in t.succ if u != RHO}; oldkids[RHO] = list(t.root_succ)
            oldpred = dict(t.pred); oldrev = dict(rev)
            C = t.subTree(y) if istree else set()
            succ[x].remove(y); pred[y].remove(x)
            if istree:
                W = Walk(succ, old, oldkids, C, x, y)
                static_checks(W, old, oldkids, C, H)
                H.arm(W, old, oldkids, oldpred, oldrev, C); H.preds = pred
            else:
                H.active = False
            M.do_dec_remove_edge_dfs(succ, pred, t, I, rev, x, y)
            if istree:
                H.active = False
                H.cnt['passes_%d' % min(H.passes, 4)] += 1
                if I != W.I:
                    H.bad('FINAL_stamps')
                else:
                    H.ok('FINAL_eq')


if __name__ == '__main__':
    args = [int(a) for a in sys.argv[1:6]]
    run(*args)
    for k in sorted(H.cnt):
        print(k, H.cnt[k])
    for k, v in H.ex.items():
        print('EX', k, v)
