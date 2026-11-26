"""The publication guard reports private manuscript paths without deleting them."""
from pathlib import Path
from unittest.mock import patch
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import unittest
from scripts.check_private_manuscripts import guarded_path, inventory, inspect, main


def entry(path, mode='100644', kind='blob'):
    return (mode + ' ' + kind + ' ' + 'a' * 40 + '\t' + path).encode('utf-8')


class ManuscriptGuardTests(unittest.TestCase):
    def test_backup_and_original_edition_paths_remain_private(self):
        for path in (
            'bfs/formal/old/manuscript_before_update.tex',
            'lnf/formal/original_editions/123/lnf_paper/paper.tex',
            'rfg_enum/formal/evidence/PAPER.PDF',
            'enum_paper/reducibleflowgraphenumeration.tex',
            'bfs_paper/table_rows.tex',
            'lnf_paper/references.bib',
            'dom_paper/dynamicdominators.tex',
            'dom_paper/dissertation/appendix_patch.tex',
            'dom/formal/backup/paper.pdf',
        ):
            self.assertTrue(guarded_path(path), path)

    def test_code_and_published_reference_areas_are_not_reclassified(self):
        for path in (
            'rfg_enum/formal/Challenge.lean',
            'rfg_enum/core.py',
            'bfs/formal/receipt.json',
            'sccreach/source/published/paper.pdf',
            'sccreach/source/journal_tex/paper.tex',
            'other/rfg_enum/paper.tex',
        ):
            self.assertFalse(guarded_path(path), path)

    def test_both_regular_file_modes_are_checked(self):
        result = inventory([entry('rfg_enum/paper.tex'),
                            entry('lnf/formal/paper.tex', '100755')], 'b' * 40)
        self.assertEqual(len(result['violations']), 2)
        self.assertFalse(result['known_research_manuscript_formats_absent'])
        self.assertEqual(result['violations'][0]['git_blob'], 'a' * 40)

    def test_links_and_gitlinks_are_not_published_file_contents(self):
        result = inventory([entry('rfg_enum/paper.tex', '120000'),
                            entry('module', '160000', 'commit'), b''], 'b' * 40)
        self.assertEqual(result['excluded_links'], 2)
        self.assertEqual(result['checked_regular_files'], 0)
        self.assertTrue(result['known_research_manuscript_formats_absent'])

    def test_scope_and_unexamined_material_are_explicit(self):
        result = inventory([entry('rfg_enum/formal/proof.lean')], 'b' * 40)
        self.assertFalse(result['repository_modified'])
        for field in ('archive_contents_checked', 'earlier_git_history_checked',
                      'ignored_or_untracked_local_papers_checked',
                      'image_purpose_or_embedded_text_checked', 'full_privacy_audit',
                      'official_workflow_result'):
            self.assertFalse(result[field], field)

    def test_unexpected_modes_fail_closed(self):
        with self.assertRaises(ValueError):
            inventory([entry('rfg_enum/paper.tex', '040000', 'tree')], 'b' * 40)
        with self.assertRaises(ValueError):
            inventory([entry('rfg_enum/paper.tex', '120000', 'tree')], 'b' * 40)

    def test_invalid_utf8_fails_closed(self):
        with self.assertRaises(UnicodeError):
            inventory([b'100644 blob ' + b'a' * 40 + b'\trfg_enum/\xff.tex'], 'b' * 40)

    def test_git_tree_is_bound_to_resolved_commit(self):
        with patch('scripts.check_private_manuscripts.subprocess.check_output',
                   side_effect=['b' * 40 + '\n', entry('rfg_enum/paper.tex') + b'\0']) as run:
            result = inspect(Path.cwd(), 'HEAD')
        self.assertEqual(result['commit'], 'b' * 40)
        self.assertEqual(run.call_args_list[1].args[0][-1], 'b' * 40)
        self.assertFalse(result['known_research_manuscript_formats_absent'])

    def test_enforcement_fails_when_a_manuscript_path_is_present(self):
        result = inventory([entry('lnf/formal/backup/paper.tex')], 'b' * 40)
        with patch('sys.argv', ['check_private_manuscripts.py', '--enforce']), \
             patch('scripts.check_private_manuscripts.inspect', return_value=result), \
             redirect_stdout(StringIO()):
            self.assertEqual(main(), 1)

    def test_enforcement_passes_a_clean_scoped_inventory(self):
        result = inventory([entry('rfg_enum/formal/Challenge.lean')], 'b' * 40)
        with patch('sys.argv', ['check_private_manuscripts.py', '--enforce']), \
             patch('scripts.check_private_manuscripts.inspect', return_value=result), \
             redirect_stdout(StringIO()):
            self.assertEqual(main(), 0)

    def test_inspection_error_never_becomes_a_passing_report(self):
        output = StringIO()
        with patch('sys.argv', ['check_private_manuscripts.py', '--enforce']), \
             patch('scripts.check_private_manuscripts.inspect', side_effect=OSError('unreadable')), \
             redirect_stdout(output), redirect_stderr(StringIO()):
            self.assertEqual(main(), 2)
        self.assertEqual(output.getvalue(), '')

    def test_manual_workflow_keeps_all_three_independent_guards(self):
        workflow = (Path(__file__).resolve().parents[2] /
                    '.github/workflows/enum-palomar.yml').read_text(encoding='utf-8')
        self.assertIn('on:\n  workflow_dispatch:\n', workflow)
        for command in (
            'scripts/check_checkout_size.py --root . --enforce',
            'scripts/check_private_manuscripts.py --root . --enforce',
            'scripts/check_interface_coverage.py',
        ):
            self.assertIn(command, workflow)
        self.assertIn("author's private-manuscript publication boundary\n"
                      '        if: always()\n', workflow)


if __name__ == '__main__':
    unittest.main()
