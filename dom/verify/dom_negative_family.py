"""Native family-local negative candidate and sparse original lifting.

For a surviving deleted head b with old idom h, retain original H arcs
entering OLD children of h, replace INTERNAL old-dominator edges by
artificial tree arcs, and compile this one auxiliary graph. This reads no
full original-graph truth on the live path. Only the remaining family H
input MASS is open; this file does not close the headline theorem.
Reachability loss uses the preserved global reference candidate.
"""

from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))

import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys

from dom_verification_layout import repository_root
ROOT = repository_root()
sys.path.insert(0,str(ROOT))
sys.path.append(str(ROOT / "lnf"))
from dom_static_certificate import NativeRankRepair, compile_certificate, check_certificate
from dom_head_completion import add_row
from dom_mincost_rank import check_queries
from dom_residual_rank import verify_charge


class LocalNegativeRepair(NativeRankRepair):
    def __init__(self,vertices,arcs,root,force_candidate=False):
        # ONE H membership per original, indexed by physical head.
        self.H_rows = {v:{} for v in range(1,len(vertices)+1)}
        self.force_candidate = force_candidate
        self._family_auxiliary = self._reachloss_compilation = None
        super().__init__(vertices,arcs,root)
        if force_candidate:
            self.fast = False  # TEST comparator only, not the active policy.

    def admit(self,token):
        super().admit(token)
        self.work["negative_H_row_put_calls"] += 1
        if self.active[token]:
            self.H_rows[self.arcs[token][1]][token] = None

    def delete(self,token):
        if not isinstance(token,int) or not 0<=token<len(self.arcs) or not self.active[token]:
            raise ValueError("invalid original token")
        self._family_deleted = token
        self._family_head = self.arcs[token][1]
        self._family_source = self.d.get(self._family_head)
        self._family_old_certificate = set(self.certificate)
        self._family_auxiliary = None
        self._reachloss_compilation = None
        self._checker_candidate = None
        self.H_rows[self._family_head].pop(token,None)
        super().delete(token)

    def candidate(self,baseline):
        if self._family_head not in self.es.reachable():
            self.work["negative_reachloss_candidate_calls"] += 1
            self.work["negative_reachloss_baselines"] += int(baseline)
            tokens = tuple(t for row in self.H_rows.values() for t in row)
            assert len(tokens)==len(self.H)
            result = compile_certificate(self.vertices,self.arcs,tokens,self.root)
            self._reachloss_compilation = tokens,result
            self._checker_candidate = dict(result.d)
            self.work["candidate_rounds"] += 1
            self.work["producer_static_dom_calls"] += 1
            self.work["candidate_H_input_slots"] += len(tokens)
            self.work["baseline_H_input_slots" if baseline else "retry_H_input_slots"] += len(tokens)
            for key,value in result.work.items():
                self.work["negative_reachloss_compiler_"+key] += value
            return dict(result.d)
        old,h = self.d,self._family_source
        assert h is not None
        # A live deleted head preserves ALL old rooted reachability.
        assert set(old) == self.es.reachable()
        kids = {v:[] for v in old}
        for v in self.vertices:
            self.work["negative_family_tree_seeds"] += 1
            if v in old and old[v] is not None:
                kids[old[v]].append(v)
        family = kids[h]
        order,todo = [],[h]
        while todo:
            v = todo.pop()
            order.append(v)
            todo.extend(reversed(kids[v]))
        domain = set(order)
        # Auxiliary positions, NOT original identities. None marks an
        # artificial arc; original token 0 remains a real identity.
        aux,original = [],[]
        for v in order:
            self.work["negative_family_domain_seeds"] += 1
            if v!=h and old[v]!=h:
                aux.append((old[v],v))
                original.append(None)
                self.work["negative_family_internal_tree_arcs"] += 1
        mass = 0
        for v in family:
            self.work["negative_family_head_seeds"] += 1
            # Insertion order is the deterministic native admission
            # order. No global H scan, sort, or family-by-token matrix.
            for token in self.H_rows[v]:
                mass += 1
                u,x = self.arcs[token]
                assert self.active[token] and x==v
                if u not in domain:
                    assert u not in old  # permanently unreachable tail
                    continue
                aux.append((u,x))
                original.append(token)
        result = compile_certificate(tuple(order),aux,tuple(range(len(aux))),h)
        tree = dict(old)
        for v in order:
            if v==h:
                continue
            if old[v]==h:
                tree[v] = result.d[v]
            else:
                assert result.d[v] == old[v]
        selected = {original[t] for t in result.tokens if original[t] is not None}
        self._family_auxiliary = tuple(order),tuple(aux),result,selected
        self._checker_candidate = dict(tree)
        self.work["candidate_rounds"] += 1
        self.work["producer_static_dom_calls"] += 1
        self.work["candidate_H_input_slots"] += mass
        self.work["baseline_H_input_slots" if baseline else "retry_H_input_slots"] += mass
        self.work["negative_live_family_candidate_calls"] += 1
        for key,value in result.work.items():
            self.work["negative_family_compiler_"+key] += value
        return tree

    def negative_certificate_tokens(self):
        if self._family_auxiliary is None:
            self.work["negative_reachloss_certificate_calls"] += 1
            assert self._reachloss_compilation is not None
            return tuple(sorted(self._reachloss_compilation[1].tokens))
        selected = self._family_auxiliary[3]
        tokens = (self._family_old_certificate-{self._family_deleted}) | selected
        assert len(tokens) <= 4*len(self.vertices)
        assert tokens <= self.H and all(self.active[t] for t in tokens)
        self.work["negative_live_sparse_certificate_calls"] += 1
        self.work["negative_live_sparse_certificate_input"] += len(tokens)
        return tuple(sorted(tokens))

    def check(self):
        super().check()
        assert set(self.H) == {t for row in self.H_rows.values() for t in row}
        if self._family_auxiliary is not None or self._reachloss_compilation is not None:
            if self._reachloss_compilation is not None:
                tokens,result = self._reachloss_compilation
                check_certificate(self.vertices,self.arcs,tokens,self.root,result)
            else:
                vertices,arcs,result,selected = self._family_auxiliary
                check_certificate(vertices,arcs,tuple(range(len(arcs))),self._family_source,result)
            from dominators import tarjan_doms
            graph = {v:[] for v in self.vertices}
            for token in self.H:
                u,v = self.arcs[token]
                graph[u].append(v)
            # AFTER the actual update and all producer answers: exact
            # auxiliary faithfulness versus an independent full-H solve.
            assert self._checker_candidate == dict(tarjan_doms(self.root,graph,use_ds=False).pred)
            self.work["checker_full_H_faithfulness_calls"] += 1
            self.work["checker_full_H_faithfulness_input"] += len(self.H)
        n,m = len(self.vertices),len(self.arcs)
        assert self.work["negative_live_sparse_certificate_input"] <= 4*m*n
        assert self.work["negative_reachloss_certificate_calls"] <= n
        assert self.work["negative_reachloss_candidate_calls"] <= 2*min(n,m)

    def report(self):
        return dict(super().report(),native_family_negative_candidate=True,
            original_sparse_lift_used=True,negative_family_input_mass_closed=False,
            negative_certificate_compression_bound_closed=True,
            forced_candidate_comparator=self.force_candidate,general_total_bound_closed=False)


def audit_word(vertices,arcs,word,root=0,force_candidate=False):
    actor = LocalNegativeRepair(vertices,arcs,root,force_candidate)
    actor.check()
    ledger = set()
    for token in word:
        actor.delete(token)
        actor.check()
        verify_charge(actor,ledger)
        check_queries(actor)
    return actor.report()


def grading_family(eras,heads):
    """All genuine cuts, beta=0: price unrelated loaded siblings honestly.

    Centers form one trunk, each has TWO private bank tails, and the
    terminal heads receive every bank tail. Only head-in-arcs are deleted.
    This is a constructor obstruction, not a lower bound for the problem.
    """
    assert eras>=2 and heads>=1
    terminal = tuple(range(3*eras+1,3*eras+heads+1))
    vertices = tuple(range(3*eras+heads+1))
    banks = {e:(eras+2*e-1,eras+2*e) for e in range(1,eras+1)}
    arcs = [(e-1,e) for e in range(1,eras+1)]
    arcs += [(e,u) for e in banks for u in banks[e]]
    arcs += [(u,v) for v in terminal for e in banks for u in banks[e]]
    arcs += [(0,v) for v in terminal]
    token_of = {edge:i for i,edge in enumerate(arcs)}
    actor,ledger = LocalNegativeRepair(vertices,arcs,0),set()
    actor.check()
    word = []
    for e in range(eras):
        for v in terminal:
            tokens = [token_of[0,v]] if e==0 else [token_of[u,v] for u in banks[e]]
            for token in tokens:
                actor.delete(token)
                actor.check()
                verify_charge(actor,ledger)
                check_queries(actor)
                word.append(token)
            assert actor.d[actor.index[v]] == actor.index[e+1]
    row = actor.report()
    # Each first root-feed deletion has a one-tail H candidate and loads
    # that head's bank star. Subsequent cuts scan remaining sibling rows.
    expected = eras*heads+(eras*(eras+1)-1)*heads*(heads+1)//2
    assert row.get("baseline_H_input_slots",0) == expected
    assert row.get("true_parent_changes",0) == eras*heads
    assert row.get("stars_loaded",0) == heads
    assert row.get("forest_replacements",0) == 0
    assert row.get("residual_negative_input_visits",0) == heads*eras*(eras+1)
    assert row.get("negative_reachloss_candidate_calls",0) == 0
    return dict(row,eras=eras,heads=heads,word=word,
        formula_baseline_H_input=expected,baseline_ratio=expected/(len(vertices)*len(arcs)),
        true_main_parent_law=True,constructor_family_rebuild_bound_refuted=True,
        general_conjecture_refuted=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--random-words",type=int,default=100)
    parser.add_argument("--seed",type=int,default=20261017)
    parser.add_argument("--exhaustive-four",action="store_true")
    parser.add_argument("--output",type=Path,default=ROOT / "dom/dom_negative_family_results.json")
    args = parser.parse_args()
    rng,rows = random.Random(args.seed),{False:Counter(),True:Counter()}
    for _ in range(args.random_words):
        n = rng.randrange(3,11)
        arcs = [(u,v) for u in range(n) for v in range(n) if rng.random()<.33]
        rng.shuffle(arcs)
        word = list(range(len(arcs)))
        rng.shuffle(word)
        for forced in (False,True):
            add_row(rows[forced],audit_word(tuple(range(n)),arcs,word,force_candidate=forced))
    seed = [(0,1),(0,2),(0,4),(1,3),(4,3),(2,3),(1,4),(3,4)]
    nested = [(0,1),(1,2),(2,3),(1,4),(3,4),(3,5),(4,5),(5,4)]
    guards = dict(upstream=audit_word(tuple(range(5)),seed,[2]),
        forced_upstream=audit_word(tuple(range(5)),seed,[2],force_candidate=True),
        nested=audit_word(tuple(range(6)),nested,[3]),
        forced_nested=audit_word(tuple(range(6)),nested,[3],force_candidate=True),
        reachloss=audit_word(tuple(range(4)),[(0,1),(1,2),(2,1),(0,3),(2,3)],[0]),
        parallel=audit_word(tuple(range(4)),[(0,1),(0,1),(0,2),(1,3),(2,3),(3,1),(3,3)],[0,1,4,6,2,3,5]))
    result = dict(seed=args.seed,random_words=args.random_words,random=dict(rows[False]),
                  forced_random=dict(rows[True]),guards=guards,general_bound_closed=False)
    result["grading_words"] = [grading_family(e,h) for e,h in
        ((2,2),(3,3),(4,4),(6,6),(8,8),(12,12),(16,16),(3,7),(7,3))]
    if args.exhaustive_four:
        choices = [(u,v) for u in range(4) for v in range(4) if u!=v]
        totals = {False:Counter(),True:Counter()}
        for mask in range(1<<len(choices)):
            arcs = [e for i,e in enumerate(choices) if mask>>i&1]
            for token in range(len(arcs)):
                for forced in (False,True):
                    add_row(totals[forced],audit_word(tuple(range(4)),arcs,[token],force_candidate=forced))
        result["exhaustive_four"],result["forced_exhaustive_four"] = dict(totals[False]),dict(totals[True])
    args.output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n",encoding="utf-8")
    keys = ("original_deletions","negative_live_family_candidate_calls",
            "negative_live_sparse_certificate_input","negative_reachloss_certificate_calls",
            "candidate_H_input_slots","checker_full_H_faithfulness_calls")
    print(json.dumps(dict(status="PASS",random={k:result["random"].get(k,0) for k in keys},
                         forced_random={k:result["forced_random"].get(k,0) for k in keys}),indent=2))


if __name__ == "__main__":
    main()
