'''SLOW policy ablations and a certified quiet-tree residual-input guard.

Negative controls are NOT the active algorithm or a problem lower bound.
The loop-retirement variant has a separate proved O(G+mn) overhead, not a
closed general U bound. All diagnostics run after native answers.
'''
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dom_layout import source_matches_receipt
import dom_causal_incidence_audit as incidence
from dom_causal_bicycle import traced_audit
from dom_global_causal_credit import classify
from dom_head_target_packet import HeadTargetPacketWave
from dom_live_group_packet import LiveGroupPacketWave,catalog_checker
from dom_support_mass_packet import SupportMassPacketWave
from dom_sparse_support_packet import SparseSupportPacketWave
from dom_stable_certificate_packet import StableCertificatePacketWave,CausalSeedSupportPacketWave
from dom_semantic_loop_packet import SemanticLoopPacketWave
from dom_live_group_attack import family as comb
from dom_firstoffer_shadow import family as shadow
from dom_research_reset import exact_dominators,Work
from dom_retained_offer import MembershipIndex
from dom_retained_packet import checker,support_checker
from dom_frontier_wave import NoOracle
from dom_pseudoforest_charge import charge
from dom_causal_bicycle import composed_family


class SortedTarget(HeadTargetPacketWave):
    def _interior_order(self,parent,children,roots):
        return sorted(parent)


class PreorderTarget(HeadTargetPacketWave):
    def _interior_order(self,parent,children,roots):
        out=[];stack=list(reversed([0]+sorted(roots)))
        while stack:
            v=stack.pop();out.append(v)
            stack.extend(reversed(sorted(children[v])))
        assert len(out)==len(parent) and len(set(out))==len(out)
        return out


def policy_audit(names,arcs,word,cls,work):
    saved=incidence.ObservedHeadTarget
    class Observed(cls):
        def delete(self,t):
            self.observed_reads=[];super().delete(t)
        def _incoming(self,h):
            for t in super()._incoming(h):
                self.observed_reads.append((h,self.owner[t]));yield t
    incidence.ObservedHeadTarget=Observed
    try:
        row,*_,actor=incidence.audit(names,arcs,word,flat=True,fixed_tree=True,details=True)
        summary=classify(row,actor,arcs,word,work)
        # Retain the actual minimal failed Hall cut, not the whole census.
        if summary['cut_below']:
            relation=summary['witness']
            summary['hall_incidence_subset']=[relation[i] for i in summary['cut_below']['events']]
        summary.pop('witness')
        return summary
    finally:
        incidence.ObservedHeadTarget=saved


def quiet_family(followers=0):
    arcs=[(0,1),(0,5),(1,3),(5,6),(6,2),(6,7),(3,4),
          (3,2),(2,3),(2,4),(4,2)]
    # Each x is permanently dominated by 4; x->4 is no simple-root-path arc.
    arcs.extend(e for x in range(8,8+followers) for e in ((4,x),(x,4)))
    arcs.append((7,4))
    return tuple(range(8+followers)),arcs,[4]


def quiet_guard(work,persistent=False):
    names,arcs,word=quiet_family()
    row,*_,actor=traced_audit(names,arcs,word,persistent)
    before,after=actor.initial_frame,actor.frames[0]
    assert before[2]['tree_parent']==6 and after[2]['tree_parent']==3
    assert all(before[v]['gamma']==after[v]['gamma'] and
               before[v]['level']==after[v]['level'] for v in before)
    assert row['U']==5 and row['paid']==4
    assert [e['group'] for e in row['events']]==[2,8,6,9,11]
    truth,_,_=exact_dominators(names,[e for i,e in enumerate(arcs) if i!=4],0,Work())
    assert truth=={0:None,1:0,2:0,3:0,4:0,5:0,6:5,7:6}
    # Reconstruct the previous certificate and actual head seed AFTER answer.
    old_tokens={arcs.index((f['tree_parent'],v)) for v,f in before.items()}
    old_tokens.update(arcs.index(f['driver']) for f in before.values())
    assert old_tokens==set(range(10))
    K=(old_tokens-{4})|{arcs.index((f['tree_parent'],v)) for v,f in after.items()}
    K.update(i for i,e in enumerate(arcs) if e[1]==2 and i!=4)
    assert K==set(range(11))-{4}
    partial,_,_=exact_dominators(names,[arcs[i] for i in sorted(K)],0,Work())
    assert partial[3]==1 and partial[2]==partial[4]==3
    parent={0:None,2*actor.root+1:0}
    for v,f in after.items():
        p=2*actor.index[v]
        parent[p]=2*actor.index[f['tree_parent']]+1;parent[p+1]=p
    paths=MembershipIndex(parent,work)
    for b in (2,3,4):
        u,v=before[b]['driver']
        assert before[b]['witness']==2*actor.root+1
        assert not paths.on_path(before[b]['witness'],2*actor.index[u]+1,2*actor.index[v])
    return dict(persistent=persistent,names=names,arcs=arcs,word=word,
                before=before,after=after,U=5,paid=4,
                previous_certificate=sorted(old_tokens),prepass_tokens=sorted(K),
                full_answer=truth,prepass_answer=partial,
                all_labels_and_levels_flat=True,genuine_TREE_reparent=True,
                matching=classify(row,actor,arcs,word,work),not_a_bound_refutation=True)


def compare_loop_filter(names,arcs,word,work,root=0):
    traps=Counter()
    with NoOracle(traps):
        old=HeadTargetPacketWave(names,arcs,root)
        new=SemanticLoopPacketWave(names,arcs,root)
    initial_removed=new.work['loop_permanent_retires']
    for t in word:
        with NoOracle(traps):
            old.delete(t);new.delete(t)
        # Fixed answers precede EVERY independent checker and comparison.
        for actor in (old,new):
            checker(actor);support_checker(actor);catalog_checker(actor)
        assert (old.d,old.gamma,old.gparent,old.driver,old.certificate)==(
            new.d,new.gamma,new.gparent,new.driver,new.certificate)
        assert new.work['catalog_live_group_yields']<=old.work['catalog_live_group_yields']
        work['equal_prefixes']+=1
    assert traps['live_oracle_calls']==0
    return dict(n=len(names),m=len(arcs),deletions=len(word),
        initial_semantic_retires=initial_removed,
        semantic_retires=new.work['loop_permanent_retires'],
        old_discovery_yields=old.work['catalog_live_group_yields'],
        new_discovery_yields=new.work['catalog_live_group_yields'],
        identity_at_every_prefix=True,overhead_budget_proved=True,
        general_bound_closed=False,new_work=dict(new.work))


def filtered_census(names,arcs,word,work):
    '''Post-answer flags distinguish genuinely priced inputs from R.'''
    saved=incidence.ObservedHeadTarget
    class ObservedFiltered(SemanticLoopPacketWave):
        def __init__(self,*args,**kwargs):
            super().__init__(*args,**kwargs)
            self.post_flags=[]
        def delete(self,t):
            self.observed_reads=[];super().delete(t)
            # The native answer/certificate is fixed BEFORE this observer.
            flags={}
            for h,g in self.observed_reads:
                u,b=self.arcs[self.members[g][0]]
                assert b==h and not self._known_useless(u,b)
                p=self.es.parent_token.get(h)
                primary=p is not None and self.owner[p]==g
                v=u
                while v is not None and v!=h:
                    v=self.d.get(v)
                terminal=u not in self.d or v==h
                flags[g]=(primary,terminal)
            self.post_flags.append(flags)
        def _incoming(self,h):
            for t in super()._incoming(h):
                self.observed_reads.append((h,self.owner[t]));yield t
    incidence.ObservedHeadTarget=ObservedFiltered
    try:
        row,*_,actor=incidence.audit(names,arcs,word,details=True)
    finally:
        incidence.ObservedHeadTarget=saved
    tree_inputs=terminal_inputs=0;remaining=[];terminal_step={}
    for event in row['events']:
        step,g=event['step'],event['group']
        primary,terminal=actor.post_flags[step][g]
        if primary:
            tree_inputs+=1
        elif terminal:
            terminal_inputs+=1
            assert g not in terminal_step or terminal_step[g]==step
            terminal_step[g]=step
        else:
            remaining.append(event)
    assert tree_inputs<=4*len(names)*len(word)
    assert terminal_inputs<=4*len(actor.members)
    assert tree_inputs+terminal_inputs+len(remaining)==row['U']
    reduced=dict(row,U=len(remaining),events=remaining)
    summary=classify(reduced,actor,arcs,word,work)
    summary.pop('witness')
    return dict(filtered_U=row['U'],primary_inputs=tree_inputs,
        new_terminal_inputs=terminal_inputs,R=len(remaining),
        R_excess_B=charge(reduced,work)['B'],matching=summary,
        observer_is_slow=True,new_classes_independently_priced=True,
        R_bound_proved=False)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--random',type=int,default=100)
    parser.add_argument('--seed',type=int,default=20261109)
    parser.add_argument('--exhaustive-four',action='store_true')
    parser.add_argument('--output',type=Path,default=HERE/'dom_global_credit_policy_results.json')
    args=parser.parse_args()
    work=Counter()
    guards=[quiet_guard(work,p) for p in (False,True)]
    policies=(LiveGroupPacketWave,SupportMassPacketWave,SparseSupportPacketWave,
              StableCertificatePacketWave,CausalSeedSupportPacketWave,
              HeadTargetPacketWave,SortedTarget,PreorderTarget)
    rows=[]
    for name,family in (('comb',comb),('shadow',shadow)):
        names,arcs,word,*_=family(8,8)
        for cls in policies:
            rows.append(dict(kind=name,k=8,policy=cls.__name__,
                summary=policy_audit(names,arcs,word,cls,work)))
    for k in (12,16):
        names,arcs,word,*_=comb(k,k)
        for cls in (LiveGroupPacketWave,HeadTargetPacketWave,SortedTarget,PreorderTarget):
            rows.append(dict(kind='comb',k=k,policy=cls.__name__,
                summary=policy_audit(names,arcs,word,cls,work)))
    assert next(r for r in rows if r['kind']=='comb' and r['k']==8 and r['policy']=='SortedTarget')['summary']['capacity']==2
    filtered=[]
    for followers in (0,1,8,32,64):
        row=compare_loop_filter(*quiet_family(followers),work)
        assert row['initial_semantic_retires']==followers
        assert row['old_discovery_yields']==9+followers and row['new_discovery_yields']==9
        filtered.append(dict(followers=followers,summary=row))
    root_guards=[
        (tuple(range(6)),[(3,0),(3,1),(0,2),(1,2),(2,4),(4,0),(4,4),(4,5)],
         [2,5,6,0,3,1,4,7],3),
        ((None,0,'a',('b',1)),[(None,0),(0,'a'),('a',0),('a',('b',1)),
         (('b',1),('b',1)),(None,('b',1))],[2,4,0,3,1,5],None)]
    named=[compare_loop_filter(ns,aa,ww,work,root) for ns,aa,ww,root in root_guards]
    census=[]
    for name,family,k,width in (('bicycle',composed_family,2,3),
            ('bicycle',composed_family,8,3),('comb',comb,16,16),
            ('shadow',shadow,8,8)):
        ns,aa,ww,*_=family(k,width)
        census.append(dict(kind=name,k=k,width=width,
            summary=filtered_census(ns,aa,ww,work)))
    census.append(dict(kind='quiet',summary=filtered_census(*quiet_family(32),work)))
    rng=random.Random(args.seed);totals=Counter()
    for _ in range(args.random):
        n=rng.randrange(2,17);names=tuple(range(n))
        arcs=[e for e in ((u,v) for u in names for v in names if rng.random()<.3)
              for _ in range(rng.randrange(1,4))]
        word=list(range(len(arcs)));rng.shuffle(word)
        row=compare_loop_filter(names,arcs,word,work)
        for key in ('deletions','initial_semantic_retires','semantic_retires','old_discovery_yields','new_discovery_yields'):
            totals[key]+=row[key]
    exhaustive=0
    if args.exhaustive_four:
        choices=[(u,v) for u in range(4) for v in range(4) if u!=v]
        for mask in range(1<<len(choices)):
            aa=[e for i,e in enumerate(choices) if mask>>i&1]
            for t in range(len(aa)):
                compare_loop_filter(tuple(range(4)),aa,[t],work)
                exhaustive+=1
        assert exhaustive==24576
    prior=HERE/'dom_global_causal_credit_results.json'
    frozen=json.loads(prior.read_text())
    for f,digest in frozen['source_sha256'].items():
        assert source_matches_receipt(HERE/f,digest),f
    deps=tuple(frozen['source_sha256'])+('dom_global_credit_policy.py',
        'dom_semantic_loop_packet.py','dom_research_reset.py')
    result=dict(guards=guards,rows=rows,filtered=filtered,named=named,census=census,
        exhaustive_four=exhaustive,seed=args.seed,
        random_words=args.random,totals=dict(totals),work=dict(work),
        active_producer_changed=False,filtered_variant_decremental_only=True,
        global_Hall_bound_proved=False,general_bound_closed=False,
        frozen_input_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),
        source_sha256={f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in deps})
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status='PASS',policy_rows=len(rows),random_words=args.random,
        totals=dict(totals),exhaustive_four=exhaustive,quiet_U=5,
        general_bound_closed=False,output=str(args.output))))


if __name__=='__main__':
    main()
