"""
lex_cert.py -- replay validity, pivot-tree certificates, and shared
dynamic LexBFS maintenance. Current contract: bfs/SPEC.md; historical
development and defect records: bfs/HISTORY.md.

Design note (the PartitionRefinement question):
  check_replay REUSES graph.PartitionRefinement unchanged.  The replay
  loop is do_lex_bfs's loop with pop() replaced by a front-cell
  membership assertion -- the pivot/split mechanics (split-before,
  priors grouping, empty-cell removal) are identical by construction,
  which is what makes the oracle trustworthy as "could do_lex_bfs have
  produced this order under some tie-breaking". The pivot tree is an
  annotation layer recording split events on this same engine
  (parent / pivot / side per cell), not a replacement structure.

Complexity: O(n + sum outdeg) = O(n + m) per check, versus the
quadruple-loop is_lex_bfs.  This is the fast oracle every later
milestone builds on.

Conventions pinned by C1 (validated empirically below):
  - A candidate order covers exactly the reachable-from-root set and
    has the root at position 1, matching do_lex_bfs output.  is_lex_bfs
    alone does not enforce this (it accepts e.g. an isolated vertex
    anywhere, vacuously); the equivalence claim quantifies over
    root-first orders of the reachable set only.
  - Self-loops are ignored (as in do_lex_bfs).
"""

import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(              # repo root:
    os.path.dirname(os.path.abspath(__file__)))) # graph, bfs_lex

import graph
import itertools
from bfs_tree import BFSTree
from adjacency import link_rows


class ReplayError:
    """First point where the replay's front-cell rule fails.

    time:   1-based position in the order at which the violation occurred
            (len(order)+1 means the order ended while reachable vertices
            remained).
    node:   the offending vertex.
    front:  contents of the front cell at that moment (list), if relevant.
    reason: human-readable violation category.
    """
    def __init__(self, time, node, front, reason):
        self.time, self.node, self.front, self.reason = time, node, front, reason

    def __repr__(self):
        return (f"ReplayError(t={self.time}, node={self.node}, "
                f"front={self.front}, {self.reason})")


def check_replay(bfs_int, bfs_revint, succ, root=None):
    """Replay-validity oracle (SPEC D1).  Returns None if bfs_revint is a
    valid lex BFS order of the reachable set, else a ReplayError for the
    FIRST violation.

    Replays do_lex_bfs's partition refinement over the candidate order:
    at each step the next vertex must lie in the front cell; then it is
    removed and its successors are refined (hits split out before their
    current cell, grouped per source cell exactly as in do_lex_bfs).

    root: the intended BFS root.  If given, the order must begin with it;
    if omitted the root is taken from position 1 (legacy call sites).
    Either way the empty order is REJECTED: the reachable set of a rooted
    graph always contains the root, so no valid order is empty.
    """
    n = len(bfs_revint)
    if n == 0:
        return ReplayError(1, root, None,
                           "empty order: the root must appear at position 1")
    if root is None:
        root = bfs_revint[1]
    elif bfs_revint.get(1) != root:
        return ReplayError(1, bfs_revint.get(1), None,
                           "order does not begin with the root")
    parts = graph.PartitionRefinement(succ.keys())
    parts.split(root)
    reachable = {root}

    for t in range(1, n + 1):
        x = bfs_revint.get(t)
        if x is None or x not in parts.sdict:
            return ReplayError(t, x, None, "missing position or reused node")
        if x not in reachable:
            return ReplayError(t, x, None, "unreachable node in order")
        front = parts.seq.headval
        if parts.sdict[x] is not front:
            return ReplayError(t, x, front.dataval.get_nodes(),
                               "front-cell rule violated")
        parts.remove(x)
        priors = {}
        for y in succ[x]:
            if y == x:
                continue
            reachable.add(y)
            s = parts.find(y)
            if s is not None:
                if s in priors:
                    parts.move(y, priors[s])
                else:
                    priors[s] = parts.split(y)

    if not parts.isEmpty():
        z = parts.next(None)
        if z in reachable:
            return ReplayError(n + 1, z, None,
                               "order ended but front vertex is reachable")
    return None


def is_replay_bfs(bfs_int, bfs_revint, succ):
    """Boolean convenience wrapper over check_replay."""
    return check_replay(bfs_int, bfs_revint, succ) is None


# ─────────────────────────────────────────────────────────────────────────────
# Helpers for the equivalence tests
# ─────────────────────────────────────────────────────────────────────────────

def reachable_from(root, succ):
    """Set of vertices reachable from root (root included)."""
    seen, stack = {root}, [root]
    while stack:
        x = stack.pop()
        for y in succ[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def order_dicts(order):
    """Build (bfs_int, bfs_revint) from a vertex sequence."""
    bfs_int = {v: i + 1 for i, v in enumerate(order)}
    bfs_revint = {i + 1: v for i, v in enumerate(order)}
    return bfs_int, bfs_revint


def _disagreement(order, succ, pred):
    """Return (replay_ok, lex_ok) for a candidate order; None if they agree."""
    from bfs_lex import is_lex_bfs
    bfs_int, bfs_revint = order_dicts(order)
    replay_ok = is_replay_bfs(bfs_int, bfs_revint, succ)
    lex_ok = is_lex_bfs(bfs_int, bfs_revint, pred)
    if replay_ok != lex_ok:
        return replay_ok, lex_ok
    return None


# ═════════════════════════════════════════════════════════════════════════════
# M1 — the pivot tree certificate (SPEC D2)
# ═════════════════════════════════════════════════════════════════════════════
#
# The tree is an ANNOTATION LAYER over the same PartitionRefinement
# mechanics used by check_replay/do_lex_bfs: a side-map from live cells
# (seq nodes) to tree Cells records every refinement event as it
# happens.  Three event kinds:
#
#   rootsplit  time 0     — the convention split isolating the root
#   pop / rest time t     — vertex v_t leaves its cell (v_t becomes a leaf)
#   hit / miss time t     — pivot v_t splits a later cell into
#                           (cell ∩ succ(v_t), cell ∖ succ(v_t))
#
# Notes:
#  - Members are stored ONLY at leaves (popped singletons + the
#    unreachable residue); internal cells are implicit intervals.
#  - A pivot that hits EVERY member of a cell produces a miss child that
#    never acquires a leaf.  These empty-miss events are deterministic
#    given (order, graph), so they are kept (no pruning; pointer
#    identity stays stable for later maintenance) and reproduced exactly
#    by a from-scratch rebuild — structural comparison includes them.
#  - Size: #cells <= 2*(pops + hit-splits) + 3 = O(n + m).

class ReplayViolation(Exception):
    """Raised by build_certificate(order=...) on an invalid order."""
    def __init__(self, err):
        super().__init__(repr(err))
        self.err = err


class Cell:
    """One node of the pivot tree."""
    __slots__ = ("parent", "children", "pivot", "side", "time", "members")

    def __init__(self, parent=None, pivot=None, side=None, time=0):
        self.parent, self.pivot, self.side, self.time = \
            parent, pivot, side, time
        self.children = []
        self.members = []           # leaves only

    def __repr__(self):
        tag = f"{self.side}@{self.time}" + \
              (f":{self.pivot}" if self.pivot is not None else "")
        return f"Cell({tag}, members={self.members})" if not self.children \
            else f"Cell({tag}, {len(self.children)} children)"


class Certificate:
    """Pivot tree + vertex->leaf maps (SPEC D2)."""

    def __init__(self):
        self.root = None            # single root Cell (the initial cell)
        self.leaf = {}              # vertex -> its leaf Cell (popped verts)
        self.pop_rest = {}          # vertex -> 'rest' sibling Cell | None
        self.residue = []           # unreachable vertices (never popped)
        self._residue_tip = None    # cached end of the never-hit chain

    # ── views ────────────────────────────────────────────────────────

    def leaf_order(self):
        """All leaf members in tree DFS order (children in list order)."""
        out, stack = [], [self.root]
        while stack:
            c = stack.pop()
            if c.children:
                stack.extend(reversed(c.children))
            else:
                out.extend(c.members)
        return out

    def size(self):
        """Total number of Cells."""
        count, stack = 0, [self.root]
        while stack:
            c = stack.pop()
            count += 1
            stack.extend(c.children)
        return count

    def slice_members(self, v):
        """Rooted-replay slice of NON-ROOT vertex v: members of v's cell
        at time σ(v)-1 (v included).  The standard lex BFS slice of the
        distinguished root is the whole reachable set (all labels are
        initially empty) and is handled separately -- for the root this
        method returns [root], the rooted-replay cell, NOT the standard
        slice."""
        rest = self.pop_rest.get(v)
        if rest is None:
            return [v]
        out, stack = [v], [rest]
        while stack:
            c = stack.pop()
            if c.children:
                stack.extend(c.children)
            else:
                out.extend(c.members)
        return out

    def cell_at_time(self, v, T):
        """v's live cell at time T (just after pivot v_T finished acting):
        the deepest ancestor-or-self of leaf(v) with creation time <= T.
        O(#events on v's chain later than T)."""
        node = self.leaf[v]
        while node.time > T:
            node = node.parent
        return node

    def _cache_residue_tip(self, node):
        """Cache the rightmost leaf below an initial or retained cell."""
        while node.children:
            node = node.children[1]
        self._residue_tip = node

    def residue_anchor(self, T):
        """Save the never-hit cell just before T, before boundary edits.

        Its object survives the correction and resume. The ascent crosses
        only cells created at the boundary or in the old suffix.
        """
        node = self._residue_tip
        assert node is not None, "certificate residue cache is not initialized"
        while node.parent is not None and node.time >= T:
            node = node.parent
        return node

    def register_vertex(self, v):
        """Track a brand-new (necessarily unreachable) vertex: append it
        to the never-hit miss chain so the maintained tree matches a
        from-scratch rebuild whose succ contains v.  No-op if tracked.

        Cost: O(1) on initialized, maintained certificates. The cached
        never-hit leaf is initialized during build_certificate. An active
        update saves a retained ancestor before its boundary correction
        and repairs the cache from that ancestor before returning. Those
        walks cross boundary and suffix events; registration does no walk.
        """
        if v in self.leaf:
            return
        root = self.root
        if not root.children:
            # certificate was built on a single-vertex graph: re-create
            # the rootsplit that split() elides for singleton cells
            old = root
            new_init = Cell(None, None, "init", 0)
            old.parent = new_init
            old.side = "rootsplit"
            rest = Cell(new_init, None, "rest", 0)
            new_init.children = [old, rest]
            self.root = new_init
            node = rest
        else:
            node = self._residue_tip
            assert node is not None and not node.children, "residue cache is not a leaf"
        self._residue_tip = node
        node.members.append(v)
        self.leaf[v] = node
        self.residue.append(v)

    def cocell_at_pop(self, u, v, tu):
        """Was v in u's live cell at the moment u was popped (time tu)?
        Cost: O(ancestor distance) from leaf(v) up to u's pop-rest cell
        in general.  For the calls issued by derive_flat -- u, v adjacent
        in the order -- only a constant number of same/next-time events
        sit on that chain, so those calls are O(1)."""
        target = self.pop_rest.get(u)
        if target is None:
            return False
        node = self.leaf.get(v)
        while node is not None and node.time >= tu:
            if node is target:
                return True
            node = node.parent
        return False


def cert_equal(a, b):
    """Structural event-equivalence of two COMPLETE certificates
    (SPEC D3.2).  The certificate is the event tree TOGETHER with its
    operational lookup maps, so beyond events/children/members this
    also verifies (artifact audit):
      * leaf and pop_rest map every key to CORRESPONDING nodes, via
        the node correspondence built during the structural traversal
        (None handled explicitly), and
      * the residue lists agree as duplicate-free sets.
    Iterative: certificate chains can be Θ(n) deep (e.g. star graphs).
    Members compare as VERTEX SETS (vertices are hashable dict keys);
    repr-string comparison could conflate distinct vertices."""
    corr = {}                     # id(node of a) -> corresponding node of b
    stack = [(a.root, b.root)]
    while stack:
        x, y = stack.pop()
        corr[id(x)] = y
        if (x.pivot, x.side, x.time) != (y.pivot, y.side, y.time):
            return False
        if len(x.members) != len(y.members) or \
                set(x.members) != set(y.members):
            return False           # length check catches duplicates too
        if len(x.children) != len(y.children):
            return False
        stack.extend(zip(x.children, y.children))

    def maps_match(ma, mb):
        if set(ma) != set(mb):
            return False
        for k, na in ma.items():
            nb = mb[k]
            if na is None or nb is None:
                if na is not nb:
                    return False
            elif corr.get(id(na)) is not nb:
                return False
        return True

    if not maps_match(a.leaf, b.leaf):
        return False
    if not maps_match(a.pop_rest, b.pop_rest):
        return False
    if len(a.residue) != len(b.residue) or \
            set(a.residue) != set(b.residue):
        return False
    return True


def build_certificate(virtual_root, succ, pred=None, order=None):
    """
    Run (order=None) or replay-validate (order=sequence) a lex BFS,
    recording the pivot tree.

    Returns (cert, eT, bfs_int, bfs_revint, bfs_level).

    order=None mirrors bfs_lex.do_lex_bfs step for step (same
    tie-breaking: head of the front cell), so the produced order,
    bfs_level and BFS tree are IDENTICAL to the reference — but the
    refinement history is preserved: derive_flat(cert, ...) rebuilds the
    flat partition non-destructively, dissolving the "live partition
    preservation" problem of do_lex_bfs_opt.

    order=sequence raises ReplayViolation at the first front-cell-rule
    violation (same conventions as check_replay).

    Caller-owned adjacency rows are converted to linked mutable sets
    during initialization. Subsequent neighbor scans visit live entries
    even after many deletions; conversion preserves each row's order.
    """
    link_rows(succ)
    if pred is not None:
        link_rows(pred)
    eT = BFSTree(virtual_root, use_depth=True)
    bfs_int, bfs_revint, bfs_level = {}, {}, [1]
    parts = graph.PartitionRefinement(succ.keys())
    cert = Certificate()

    # tree init: mirror parts.split(virtual_root)
    init_seq = parts.seq.headval
    init_cell = Cell(None, None, "init", 0)
    cert.root = init_cell
    root_seq = parts.split(virtual_root)
    if root_seq is init_seq:                      # |V| == 1
        fmap = {init_seq: init_cell}
    else:
        rc = Cell(init_cell, None, "rootsplit", 0)
        rest = Cell(init_cell, None, "rest", 0)
        init_cell.children = [rc, rest]
        fmap = {root_seq: rc, init_seq: rest}

    reachable = {virtual_root}
    t = 1
    norder = len(order) if order is not None else None

    while True:
        # ── select next vertex ────────────────────────────────────────
        if order is None:
            front = parts.seq.headval
            x = front.dataval.headval.dataval      # do_lex_bfs's pop head
        else:
            if t > norder:
                break
            x = order[t - 1]
            if x not in parts.sdict:
                raise ReplayViolation(ReplayError(
                    t, x, None, "missing position or reused node"))
            if x not in reachable:
                raise ReplayViolation(ReplayError(
                    t, x, None, "unreachable node in order"))
            if parts.sdict[x] is not parts.seq.headval:
                raise ReplayViolation(ReplayError(
                    t, x, parts.seq.headval.dataval.get_nodes(),
                    "front-cell rule violated"))

        # ── record pop event ─────────────────────────────────────────
        cseq = parts.sdict[x]
        fcell = fmap[cseq]
        if parts.isIsolatedItem(x):
            leafc = fcell
            cert.pop_rest[x] = None
        else:
            leafc = Cell(fcell, x, "pop", t)
            restc = Cell(fcell, x, "rest", t)
            fcell.children = [leafc, restc]
            fmap[cseq] = restc
            cert.pop_rest[x] = restc
        leafc.members = [x]
        cert.leaf[x] = leafc
        parts.remove(x)

        # ── bfs bookkeeping (verbatim do_lex_bfs) ────────────────────
        bfs_int[x] = t
        bfs_revint[t] = x
        if x != virtual_root and bfs_revint[t - 1] != virtual_root and \
           eT.level[x] != eT.level[bfs_revint[t - 1]]:
            bfs_level.append(t - 1)
        tx = t
        t += 1

        # ── pivot refinement (verbatim do_lex_bfs + event recording) ─
        priors = {}
        for y in succ[x]:
            if x == y:
                continue
            reachable.add(y)
            s = parts.find(y)
            if not s is None:
                if not y in eT.pred:
                    eT.add_node(y)
                    eT.add_edge(x, y)
                if s in priors:
                    parts.move(y, priors[s])
                else:
                    f_old = fmap[s]
                    hit = Cell(f_old, x, "hit", tx)
                    miss = Cell(f_old, x, "miss", tx)
                    f_old.children = [hit, miss]
                    if parts.isIsolatedItem(y):
                        # split() elides singleton splits, but the event
                        # is still RECORDED (empty miss): the live cell
                        # itself becomes the hit side.  Needed so that
                        # register_vertex can splice brand-new vertices
                        # into the exact history a rebuild would create.
                        fmap[s] = hit
                        priors[s] = s
                    else:
                        h = parts.split(y)
                        fmap[h] = hit
                        fmap[s] = miss
                        priors[s] = h

        # ── termination (verbatim do_lex_bfs for order=None) ─────────
        if order is None:
            nxt = parts.next(None)
            if nxt is None or not nxt in reachable:
                break

    # ── residue: unreachable vertices stay as leaf members ───────────
    if not parts.isEmpty():
        z = parts.next(None)
        if z in reachable:
            raise ReplayViolation(ReplayError(
                t, z, None, "order ended but front vertex is reachable"))
        seq = parts.seq.headval
        while True:
            members = seq.dataval.get_nodes()
            fmap[seq].members = list(members)
            for v in members:
                cert.leaf[v] = fmap[seq]     # residue members get leaf ptrs too
            cert.residue.extend(members)
            seq = seq.nextval
            if seq is parts.seq.headval:
                break

    cert._cache_residue_tip(cert.root)
    return cert, eT, bfs_int, bfs_revint, bfs_level


def derive_flat(cert, bfs_int, bfs_revint):
    """
    Flat compatibility view (corrected Perspective A, SPEC D2): a
    graph.PartitionRefinement whose cells are maximal runs of
    consecutively-popped-from-the-same-cell vertices, i.e. v_i ~ v_{i+1}
    iff v_{i+1} was still in v_i's cell when v_i was popped
    (equivalently: pred(v_i) ∩ V_<i == pred(v_{i+1}) ∩ V_<i).
    Unreachable residue vertices form one trailing set (legacy layout).
    O(n) via Certificate.cocell_at_pop.
    """
    parts = graph.PartitionRefinement()
    prev_set = None
    for i in range(1, len(bfs_revint) + 1):
        v = bfs_revint[i]
        if i > 1 and cert.cocell_at_pop(bfs_revint[i - 1], v, i - 1):
            parts.add(v, prev_set)
        else:
            parts.add(v)
            prev_set = parts.find(v)
    if cert.residue:
        first = cert.residue[0]
        parts.add(first)
        rset = parts.find(first)
        for v in cert.residue[1:]:
            parts.add(v, rset)
    return parts


# ─────────────────────────────────────────────────────────────────────────────
# Shared dynamic-repair machinery (used by bfs_dec.py and bfs_inc.py)
# ─────────────────────────────────────────────────────────────────────────────

def fringe_at(cert, bfs_int, bfs_revint, T):
    """Pass 1 of a dynamic update: group every unpopped-at-T vertex by
    its live cell at time T, in σ order (residue last).  Returns
    (groups, gidx): groups = [[tree_cell, [members σ-asc]]],
    gidx = {id(tree_cell): index}.

    Amortized O(#suffix vertices + #tree events after T): the
    leaf-to-live-cell ancestor walks are BATCHED-MEMOIZED via a
    memoization table, so each tree node with time > T is traversed
    at most once across all walks.  (Without memoization, nested
    pop/rest chains make independent walks quadratic: deleting the
    root's edge in a star graph costs Θ(n²).)"""
    n_old = len(bfs_revint)
    groups, gidx = [], {}
    memo = {}                      # id(node with time > T) -> live cell

    def live_cell(v):
        node = cert.leaf[v]
        path = []
        while node.time > T:
            k = id(node)
            if k in memo:
                node = memo[k]
                break
            path.append(node)
            node = node.parent
        for p in path:
            memo[id(p)] = node
        if RESUME_STATS is not None:
            RESUME_STATS["fringe_nodes"] = \
                RESUME_STATS.get("fringe_nodes", 0) + len(path) + 1
        return node

    def add(v):
        c = live_cell(v)
        i = gidx.get(id(c))
        if i is None:
            gidx[id(c)] = len(groups)
            groups.append([c, [v]])
        else:
            groups[i][1].append(v)

    for t in range(T + 1, n_old + 1):
        add(bfs_revint[t])
    for v in cert.residue:
        add(v)
    return groups, gidx


# Optional instrumentation: set to a dict to collect per-op counters
# (M6).  None = zero overhead on the hot path.
RESUME_STATS = None


def resume_replay(succ, pred, bfs_tree, bfs_int, bfs_revint, bfs_level,
                  cert, groups, T, residue_anchor):
    """Pass 2 of a dynamic update: rebuild the live partition from the
    corrected fringe groups and resume the lex BFS from position T+1,
    re-recording tree events with inline BFS-tree maintenance
    (first-hit reparenting; "settled" = current parent already in the
    prefix), level assignment, bfs_level stitching and unreachable /
    residue cleanup.  Mirrors build_certificate's loop event-for-event.

    Works for both directions: decremental (vertices may become
    unreachable) and incremental (residue / brand-new vertices may
    become reachable; the tree gains nodes on first hit)."""
    virtual_root = bfs_tree.virtual_root
    n_old = len(bfs_revint)

    # The caller saved this cell before the boundary correction. Holding
    # the retained anchor releases the old tip if its subtree is detached.
    cert._residue_tip = residue_anchor

    parts = graph.PartitionRefinement()
    fmap = {}
    for cellnode, members in groups:
        if cellnode is None or not members:
            continue
        seqn = None
        for v in members:
            if seqn is None:
                parts.add(v)
                seqn = parts.find(v)
            else:
                parts.add(v, seqn)
        fmap[seqn] = cellnode
        cellnode.children = []        # times > T are re-recorded below
        cellnode.members = []

    cont_popped = set()
    stats = RESUME_STATS

    def reach(v):
        if stats is not None:
            stats["pred_scanned"] = stats.get("pred_scanned", 0) + \
                len(pred[v])
        if v == virtual_root:
            return True
        for p in pred[v]:
            if p == v:
                continue
            if p in cont_popped:
                return True
            if p in bfs_int and bfs_int[p] <= T:
                return True
        return False

    # bfs_level is strictly increasing: truncate the tail >= T by
    # popping from the end, O(1 + #boundaries dropped) -- never a scan
    # of the whole list
    while bfs_level and bfs_level[-1] >= T:
        bfs_level.pop()
    if not bfs_level:
        bfs_level.append(1)

    t = T + 1
    prev = bfs_revint[T]
    hit_seen = set()

    while not parts.isEmpty():
        front = parts.seq.headval
        v = front.dataval.headval.dataval
        if not reach(v):
            break

        # pop + record (mirrors build_certificate)
        cseq = parts.sdict[v]
        fcell = fmap[cseq]
        if parts.isIsolatedItem(v):
            leafc = fcell
            cert.pop_rest[v] = None
        else:
            leafc = Cell(fcell, v, "pop", t)
            restc = Cell(fcell, v, "rest", t)
            fcell.children = [leafc, restc]
            fmap[cseq] = restc
            cert.pop_rest[v] = restc
        leafc.members = [v]
        cert.leaf[v] = leafc
        parts.remove(v)
        cont_popped.add(v)

        bfs_int[v] = t
        bfs_revint[t] = v
        if v != virtual_root and prev != virtual_root and \
           bfs_tree.level[v] != bfs_tree.level[prev]:
            if not bfs_level or bfs_level[-1] != t - 1:
                bfs_level.append(t - 1)
        prev = v
        tv = t
        t += 1

        # pivot refinement + inline tree maintenance
        if stats is not None:
            stats["succ_scanned"] = stats.get("succ_scanned", 0) + \
                len(succ[v])
        priors = {}
        for w in succ[v]:
            if w == v:
                continue
            s = parts.find(w)
            if s is None:
                continue
            if w not in hit_seen:
                hit_seen.add(w)
                par = bfs_tree.pred.get(w)
                settled = ((par == virtual_root and
                            w in bfs_tree.root_succ) or
                           (par is not None and par != virtual_root and
                            par in bfs_int and bfs_int[par] <= T))
                if not settled:
                    if par == v:
                        bfs_tree.level[w] = bfs_tree.level[v] + 1
                    else:
                        if par is None:
                            bfs_tree.add_node(w)
                        elif par != virtual_root or w in bfs_tree.root_succ:
                            bfs_tree.remove_edge(par, w,
                                                 delay_redepth=True)
                        bfs_tree.add_edge(v, w, delay_redepth=True)
                        bfs_tree.level[w] = bfs_tree.level[v] + 1
            if s in priors:
                parts.move(w, priors[s])
            else:
                f_old = fmap[s]
                hit = Cell(f_old, v, "hit", tv)
                miss = Cell(f_old, v, "miss", tv)
                f_old.children = [hit, miss]
                if stats is not None:
                    stats["events_recorded"] = \
                        stats.get("events_recorded", 0) + 1
                if parts.isIsolatedItem(w):
                    # singleton split elided but recorded (see
                    # build_certificate)
                    fmap[s] = hit
                    priors[s] = s
                else:
                    h = parts.split(w)
                    fmap[h] = hit
                    fmap[s] = miss
                    priors[s] = h

    # cleanup: newly unreachable vertices + residue bookkeeping.
    # Detach in descending OLD position (children before parents: a
    # tree parent always has an earlier position).  Old positions of
    # newly unreachable vertices are distinct integers in (T, n_old],
    # so a direct-address bucket pass replaces the former sort —
    # O(n_old - T) = O(suffix) instead of Theta(k log k).
    new_n = t - 1
    remaining = list(parts.enumerate())
    buckets = [None] * (n_old - T)
    for v in remaining:
        p = bfs_int.get(v)
        if p is not None:
            buckets[p - T - 1] = v
    for i in range(len(buckets) - 1, -1, -1):
        v = buckets[i]
        if v is None:
            continue
        par = bfs_tree.pred[v]
        if par != virtual_root or v in bfs_tree.root_succ:
            bfs_tree.remove_edge(par, v, delay_redepth=True)
        bfs_tree.remove_node(v)
        del bfs_int[v]
    for p2 in range(new_n + 1, n_old + 1):
        del bfs_revint[p2]

    cert.residue = []
    if remaining:
        seqn = parts.seq.headval
        while True:
            mem = seqn.dataval.get_nodes()
            fmap[seqn].members = list(mem)
            for v in mem:
                cert.leaf[v] = fmap[seqn]
                cert.pop_rest.pop(v, None)
            cert.residue.extend(mem)
            seqn = seqn.nextval
            if seqn is parts.seq.headval:
                break

    cert._cache_residue_tip(residue_anchor)

    if RESUME_STATS is not None:
        RESUME_STATS["ops"] = RESUME_STATS.get("ops", 0) + 1
        RESUME_STATS["suffix"] = RESUME_STATS.get("suffix", 0) + \
            (len(cont_popped) + len(remaining))
        RESUME_STATS["pops"] = RESUME_STATS.get("pops", 0) + \
            len(cont_popped)
        RESUME_STATS["T"] = T


def validate_certificate(cert, virtual_root, succ, pred, bfs_int,
                         bfs_revint):
    """D3.2: rebuild from scratch on the same order and compare
    structurally.  Test / debugging use."""
    order = [bfs_revint[i] for i in range(1, len(bfs_revint) + 1)]
    cert2, _, _, _, _ = build_certificate(virtual_root, succ, pred,
                                          order=order)
    if not cert_equal(cert, cert2):
        raise AssertionError("certificate differs from from-scratch rebuild")


# ─────────────────────────────────────────────────────────────────────────────
# M0 test suite (Claim C1: replay-validity <=> is_lex_bfs)
# ─────────────────────────────────────────────────────────────────────────────

def test_exhaustive(max_n=4, progress=True):
    """C1 over ALL digraphs n <= max_n and ALL root-first orders of the
    reachable set.  Also asserts do_lex_bfs's own output replay-checks.
    """
    from bfs_lex import do_lex_bfs
    counterexamples = []
    for n in range(1, max_n + 1):
        count = checked = 0
        for g in graph.enum_digraphs(n):
            count += 1
            if progress and count % 10000 == 0:
                print(f"  n={n}: {count} graphs...")
            succ = {k: set(v) for k, v in g.items()}
            pred = graph.succ_to_pred(succ)
            reach = reachable_from(1, succ)

            # (i) the reference algorithm's output must replay-check
            eT, bfs_int, bfs_revint, bfs_level = do_lex_bfs(1, succ, pred)
            err = check_replay(bfs_int, bfs_revint, succ, root=1)
            assert err is None, (
                f"do_lex_bfs output fails replay: g={g}, {err}")

            # (ii) all root-first orders of the reachable set: both
            # oracles must agree on validity
            rest = sorted(reach - {1})
            for perm in itertools.permutations(rest):
                order = (1,) + perm
                dis = _disagreement(order, succ, pred)
                checked += 1
                if dis is not None:
                    counterexamples.append((g, order, dis))
                    if len(counterexamples) <= 5:
                        print(f"  C1 COUNTEREXAMPLE: g={g}, order={order}, "
                              f"replay={dis[0]}, is_lex_bfs={dis[1]}")
        print(f"  n={n}: {count} graphs, {checked} orders checked, "
              f"{len(counterexamples)} disagreements")
    return counterexamples


def test_random(num_graphs=1000, max_nodes=12, orders_per_graph=20, seed=42):
    """C1 on random digraphs: the do_lex_bfs order, random shuffles of the
    reachable set (root-first), and near-valid orders obtained from the
    valid one by random adjacent transpositions (boundary stress).
    """
    import random as _random
    from bfs_lex import do_lex_bfs
    rng = _random.Random(seed)
    counterexamples = []

    for i in range(num_graphs):
        n = rng.randint(2, max_nodes)
        succ = {v: set() for v in range(1, n + 1)}
        for _ in range((n * n) >> 1):
            a, b = rng.randint(1, n), rng.randint(1, n)
            succ[a].add(b)
        pred = graph.succ_to_pred(succ)
        reach = reachable_from(1, succ)

        eT, bfs_int, bfs_revint, bfs_level = do_lex_bfs(1, succ, pred)
        err = check_replay(bfs_int, bfs_revint, succ, root=1)
        assert err is None, (
            f"do_lex_bfs output fails replay: succ={succ}, {err}")
        valid_order = [bfs_revint[t] for t in range(1, len(bfs_revint) + 1)]

        rest = sorted(reach - {1})
        for j in range(orders_per_graph):
            if j % 2 == 0 or len(valid_order) < 3:
                # random shuffle (root first)
                shuffled = rest[:]
                rng.shuffle(shuffled)
                order = tuple([1] + shuffled)
            else:
                # near-valid: a few adjacent transpositions of the valid order
                order = valid_order[:]
                for _ in range(rng.randint(1, 3)):
                    k = rng.randint(1, len(order) - 2)
                    order[k], order[k + 1] = order[k + 1], order[k]
                order = tuple(order)
            dis = _disagreement(order, succ, pred)
            if dis is not None:
                counterexamples.append((succ, order, dis))
                if len(counterexamples) <= 5:
                    print(f"  C1 COUNTEREXAMPLE: succ={succ}, order={order}, "
                          f"replay={dis[0]}, is_lex_bfs={dis[1]}")
        if (i + 1) % 200 == 0:
            print(f"  {i + 1}/{num_graphs} random graphs...")
    return counterexamples


# ─────────────────────────────────────────────────────────────────────────────
# M1 test suite (SPEC D2 properties + D3.2 comparator)
# ─────────────────────────────────────────────────────────────────────────────

def _formula_runs(bfs_int, bfs_revint, pred):
    """Reference for the flat view, independent of the tree:
    same-run(i) iff pred(v_i) ∩ V_<i == pred(v_{i+1}) ∩ V_<i,
    EXCEPT i == 1: the root is isolated by the rootsplit convention
    (matching the legacy isIsolatedItem(bfs_revint[1]) assertion), not
    by its labels."""
    runs = []
    for i in range(1, len(bfs_revint)):
        if i == 1:
            runs.append(False)
            continue
        u, v = bfs_revint[i], bfs_revint[i + 1]
        pu = {z for z in pred[u] if z in bfs_int and bfs_int[z] < i}
        pv = {z for z in pred[v] if z in bfs_int and bfs_int[z] < i}
        runs.append(pu == pv)
    return runs


def _flat_runs(flat, bfs_int, bfs_revint):
    return [flat.find(bfs_revint[i]) is flat.find(bfs_revint[i + 1])
            for i in range(1, len(bfs_revint))]


def _check_m1_properties(g_succ, virtual_root=1):
    """All M1 assertions for one graph.  Raises AssertionError on failure."""
    from bfs_lex import do_lex_bfs
    succ = {k: set(v) for k, v in g_succ.items()}
    pred = graph.succ_to_pred(succ)
    n = len(succ)
    m = sum(len(succ[v]) for v in succ)
    reach = reachable_from(virtual_root, succ)

    # 1. identical traversal to the reference implementation
    eT_ref, bi_ref, br_ref, bl_ref = do_lex_bfs(virtual_root, succ, pred)
    cert, eT, bi, br, bl = build_certificate(virtual_root, succ, pred)
    assert br == br_ref and bl == bl_ref, "traversal differs from do_lex_bfs"
    assert eT.level == eT_ref.level, "BFS tree levels differ"
    order = [br[t] for t in range(1, len(br) + 1)]

    # 2. determinism / D3.2: given-order rebuild is event-identical
    validate_certificate(cert, virtual_root, succ, pred, bi, br)

    # 3. interval property: tree DFS leaf order == σ (+ residue last)
    leaves = cert.leaf_order()
    assert leaves[:len(order)] == order, "leaf order != bfs order"
    assert set(leaves[len(order):]) == set(succ) - reach, "residue mismatch"

    # 4. size bound O(n + m)
    assert cert.size() <= 2 * (n + m) + 3, f"tree too big: {cert.size()}"

    # 5. flat view == independent prior-preds-common-prefix formula
    flat = derive_flat(cert, bi, br)
    assert _flat_runs(flat, bi, br) == _formula_runs(bi, br, pred), \
        "derive_flat differs from formula"

    # 6. slice recovery: slice(v) == unvisited vertices whose visited-pred
    #    set equals v's at time σ(v)-1 (root excluded: its isolation is
    #    the rootsplit convention, not label-derived)
    for v in order:
        if v == virtual_root:
            continue
        i = bi[v]
        pv = {z for z in pred[v] if z in bi and bi[z] < i}
        expect = {w for w in order if bi[w] >= i and
                  {z for z in pred[w] if z in bi and bi[z] < i} == pv}
        assert set(cert.slice_members(v)) == expect, f"slice({v}) wrong"

    return cert, bi, br, order, succ, pred


def test_m1_exhaustive(max_n=4, progress=True):
    """M1 properties over all digraphs n <= max_n; plus: build_certificate
    with an explicit order raises ReplayViolation exactly on the orders
    check_replay rejects (n <= 3 to keep runtime sane)."""
    for n in range(1, max_n + 1):
        count = 0
        for g in graph.enum_digraphs(n):
            count += 1
            if progress and count % 10000 == 0:
                print(f"  n={n}: {count} graphs...")
            _check_m1_properties(g)

            if n <= 3:
                succ = {k: set(v) for k, v in g.items()}
                pred = graph.succ_to_pred(succ)
                reach = reachable_from(1, succ)
                for perm in itertools.permutations(sorted(reach - {1})):
                    o = (1,) + perm
                    bi, br = order_dicts(o)
                    ok = is_replay_bfs(bi, br, succ)
                    try:
                        c, _, _, _, _ = build_certificate(1, succ, pred,
                                                          order=list(o))
                        built = True
                    except ReplayViolation:
                        built = False
                    assert built == ok, f"build/check disagree: {g}, {o}"
                    if built:
                        assert c.leaf_order()[:len(o)] == list(o)
        print(f"  n={n}: {count} graphs OK")


def test_m1_random(num_graphs=500, max_nodes=14, seed=42):
    """M1 properties on random digraphs."""
    import random as _random
    rng = _random.Random(seed)
    for i in range(num_graphs):
        n = rng.randint(2, max_nodes)
        succ = {v: set() for v in range(1, n + 1)}
        for _ in range((n * n) >> 1):
            succ[rng.randint(1, n)].add(rng.randint(1, n))
        try:
            _check_m1_properties(succ)
        except AssertionError:
            print(f"  M1 FAILURE on random graph {i}: succ={succ}")
            raise
        if (i + 1) % 100 == 0:
            print(f"  {i + 1}/{num_graphs} random graphs...")


def test_empty_order():
    """The empty order is never replay-valid: the reachable set of a
    rooted graph always contains the root (review round 4).  Also: an
    order that does not begin with the declared root is rejected."""
    succ = {1: {2}, 2: set()}
    err = check_replay({}, {}, succ, root=1)
    assert err is not None and "empty order" in err.reason, err
    err = check_replay({}, {}, succ)              # legacy no-root call
    assert err is not None, "empty order accepted without explicit root"
    bi, br = order_dicts([2, 1])
    assert check_replay(bi, br, succ, root=1) is not None, \
        "order not beginning with the declared root was accepted"


def test_cert_equal_maps():
    """The comparator must REJECT corrupted operational maps even when
    the event tree is intact (artifact audit): leaf, pop_rest (None
    case included), and residue are part of the certificate."""
    import graph as _graph

    def fresh():
        succ = {1: {2, 3}, 2: {3}, 3: set(), 4: set()}   # 4 = residue
        pred = _graph.succ_to_pred(succ)
        return succ, pred, build_certificate(1, succ, pred)

    def rejects(mutate):
        succ, pred, (cert, eT, bi, br, bl) = fresh()
        validate_certificate(cert, 1, succ, pred, bi, br)   # sane baseline
        mutate(cert)
        try:
            validate_certificate(cert, 1, succ, pred, bi, br)
        except AssertionError:
            return True
        return False

    assert rejects(lambda c: c.leaf.__setitem__(2, c.leaf[3])), \
        "corrupted leaf map accepted"
    assert rejects(lambda c: c.pop_rest.__setitem__(3, c.root)), \
        "corrupted pop_rest (None -> node) accepted"
    assert rejects(lambda c: c.pop_rest.__setitem__(2, c.root)), \
        "corrupted pop_rest (wrong node) accepted"
    assert rejects(lambda c: c.residue.append(c.residue[0])), \
        "duplicated residue member accepted"
    assert rejects(lambda c: c.residue.__setitem__(0, 2)), \
        "wrong residue member accepted"


def test_speed(n=150, seed=7):
    """Timing comparison on a valid order of a dense-ish random digraph."""
    import random as _random, time
    from bfs_lex import do_lex_bfs, is_lex_bfs
    rng = _random.Random(seed)
    succ = {v: set() for v in range(1, n + 1)}
    for _ in range(n * n // 4):
        succ[rng.randint(1, n)].add(rng.randint(1, n))
    pred = graph.succ_to_pred(succ)
    eT, bfs_int, bfs_revint, bfs_level = do_lex_bfs(1, succ, pred)

    t0 = time.perf_counter()
    for _ in range(10):
        assert check_replay(bfs_int, bfs_revint, succ, root=1) is None
    t1 = time.perf_counter()
    for _ in range(10):
        assert is_lex_bfs(bfs_int, bfs_revint, pred)
    t2 = time.perf_counter()
    print(f"  n={n}, |order|={len(bfs_revint)}: "
          f"check_replay {(t1 - t0) / 10 * 1000:.2f} ms/call, "
          f"is_lex_bfs {(t2 - t1) / 10 * 1000:.2f} ms/call "
          f"({(t2 - t1) / max(t1 - t0, 1e-12):.0f}x)")


if __name__ == "__main__":
    print("=" * 70)
    print("M0: check_replay (SPEC D1) vs is_lex_bfs (4-point) -- Claim C1")
    print("=" * 70)

    print("\n[1/3] Exhaustive: all digraphs n<=4, all root-first orders")
    ce1 = test_exhaustive(max_n=4)

    print("\n[2/3] Random: 1000 digraphs n<=12, shuffled + near-valid orders")
    ce2 = test_random()

    print("\n[3/3] Speed comparison")
    test_speed()

    print("\n[extra] Empty-order / wrong-root rejection (review round 4)")
    test_empty_order()
    print("  OK")

    print("\n[extra] Corrupted-map rejection: leaf/pop_rest/residue "
          "(artifact audit)")
    test_cert_equal_maps()
    print("  OK")

    print("\n" + "=" * 70)
    print("M1: pivot tree certificate (SPEC D2) -- properties + D3.2")
    print("=" * 70)

    print("\n[1/2] Exhaustive: all digraphs n<=4 "
          "(+ all-orders build/check agreement n<=3)")
    test_m1_exhaustive(max_n=4)

    print("\n[2/2] Random: 500 digraphs n<=14")
    test_m1_random()

    print("\nM1 PROPERTIES HOLD on all tested cases.")

    total = len(ce1) + len(ce2)
    print("\n" + "=" * 70)
    if total == 0:
        print("C1 HOLDS on all tested cases -- replay oracle validated.")
    else:
        print(f"C1 FALSIFIED: {total} disagreements found (see above).")
        print("Per SPEC.md section 3: characterize, amend the claim, "
              "pin the convention.")
    print("=" * 70)
    sys.exit(0 if total == 0 else 1)
