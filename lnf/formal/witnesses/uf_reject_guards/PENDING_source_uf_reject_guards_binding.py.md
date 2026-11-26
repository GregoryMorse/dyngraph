"""Versioned fixed-vertex UF preamble binding; all predecessor guards retained.

The immutable preceding CLI checks its own recursive products/equality guards
in a separate short-lived process under inherited limits. This bounds Python
call-stack retention; no preceding checker or limit is modified.
"""
import argparse, hashlib, json, subprocess, sys
from source_dfs_d3_binding import FORMAL, require
ROOTS = ['LNF.Reducible.DfsD3.sourceUfReject_fixedVertex_guardBinding', 'LNF.Reducible.DfsD3.sourceUfReject_nativeRowRollback']
MODULES = ['SourceUfRejectGuardBinding']
DOMAIN = 'Prepared unapplied correction; fixed-vertex endpoints, explicit succ/pred receiver parameters. BEFORE dictionary typing, successor x/y reads, predecessor y read and native integer rows; actual capture, short-circuit native membership reads and complete registration run. No AFTER/storage/content oracle or SourceOuterMemory. Separate native row rollback assumes actual consecutive add/conditional-discard normal runs; it does not assert graph preservation across the intervening DFS/dry/helper path.'
CLOSED = 'Actual native preamble derives newly_added=[] and registered=captured from original endpoint presence through real snapshot capture. Recorded had_succ/had_pred equal original successor/predecessor memberships. Native add followed by the correctly conditional discard restores EVERY integer membership and native row uniqueness, allowing changed enumeration.'
RESIDUAL = 'R01/D3/snapshot_binding partial. Next sourceUfReject_graphRows_afterDry: derive graph dictionary/row protection across actual incremental DFS and dry calls, then compose paired add/recorded-flag cleanup with sourceUfReject_nativeRowRollback for every graph row. Bind cleanup/helper/counter/return order and concrete reject dispatch, reusing complete helper observations. Self.succ/self.pred and original forest coverage/DSU role71 must be bound to legal history. Chronological Jungle/graph/read/self/operand/semantic-node layout, full rejection/fallback/rebuild, D1/D2, repair/caller, totality, physical/cost and both papers remain open. Witness/prior proofs retained; correction prepared/unapplied.'
def products():
    name = 'UF_DRY_REJECT_WHOLE_HELPER_SOURCE_BINDING.json'
    checker = FORMAL / 'source_uf_dry_reject_whole_helper_binding.py'
    raw = (FORMAL / name).read_bytes()
    checkerRaw = checker.read_bytes()
    # No --write: the unchanged checker must verify its immutable product.
    subprocess.run([sys.executable, str(checker)], check=True)
    require((FORMAL / name).read_bytes() == raw, 'Predecessor product changed during check')
    require(checker.read_bytes() == checkerRaw, 'Predecessor checker changed during check')
    previous = json.loads(raw)
    result = dict(previous)
    result['checked_predecessors_sha256'] = {name: hashlib.sha256(raw).hexdigest()}
    result['preceding_checker_sha256'] = hashlib.sha256(checkerRaw).hexdigest()
    result['predecessor_check_mode'] = 'unchanged CLI, no --write, inherited process limits, before/after bytes equal'
    result['lean_modules_sha256'] = {**previous['lean_modules_sha256'], **{
        m: hashlib.sha256((FORMAL / ('LNF/Reducible/' + m + '.lean')).read_bytes()).hexdigest() for m in MODULES}}
    result['proof_roots'] = ROOTS
    result['domain'] = DOMAIN
    result['closed_clause'] = CLOSED
    result['residual'] = RESIDUAL
    result['whole_D3_closed'] = False
    result['whole_snapshot_binding_closed'] = False
    return (json.dumps(result, indent=2) + '\n').encode()
def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    output=products();path=FORMAL/'UF_REJECT_GUARDS_SOURCE_BINDING.json'
    if args.write:path.write_bytes(output)
    else:require(path.read_bytes()==output,'Fixed-vertex preamble source binding changed')
    print('UF fixed-vertex preamble source binding passed; whole scopes partial.')
if __name__=='__main__':main()
