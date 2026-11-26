"""Check the tracked snapshot, not the physical location of private papers."""
from pathlib import Path
import json
import subprocess

ROOT = Path(__file__).resolve().parents[2]
# These are generated benchmark data, not manuscript sources. They deliberately
# stay beside their papers; the generators live in bfs/ and lnf/.
PUBLIC_PAPER_DATA = {
    'bfs_paper/tab_classes_rows.tex', 'bfs_paper/tab_drift_rows.tex',
    'bfs_paper/tab_headroom_rows.tex', 'bfs_paper/tab_order_rows.tex',
    'bfs_paper/tab_workload_rows.tex', 'lnf_paper/dom_bench_results.csv',
    'lnf_paper/dom_realcfg_results.csv', 'lnf_paper/dom_bench_tables.tex',
    'lnf_paper/dom_tab_general_body.tex', 'lnf_paper/dom_tab_red640_body.tex',
}

def main():
    tracked = subprocess.check_output(['git','-c',f'safe.directory={ROOT.as_posix()}',
        '-C',str(ROOT),'ls-files','-z']).decode().split('\0')
    leaking = [p for p in tracked if p.startswith(('bfs_paper/','lnf_paper/','dom_paper/','enum_paper/'))
               and p not in PUBLIC_PAPER_DATA]
    assert not leaking, f'Private paper paths tracked: {leaking}'
    print(json.dumps({'current_snapshot_has_no_tracked_manuscript_files': True,
        'public_paper_data_exceptions': sorted(set(tracked)&PUBLIC_PAPER_DATA),
        'physical_paper_locations_changed': False, 'git_history_purged': False},indent=2))

if __name__=='__main__':
    main()
