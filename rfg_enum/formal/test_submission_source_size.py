"""The repository-size diagnostic must count regular blobs, not history."""
import unittest
from check_submission_source_size import inventory,LIMIT


def entry(mode,kind,size,name):
    return ('%s %s %s %s\t%s'%(mode,kind,'a'*40,size,name)).encode('utf-8')


class SourceSizeTests(unittest.TestCase):
    def test_symlinks_gitlinks_and_blank_records_are_not_regular_blobs(self):
        result = inventory([entry('100644','blob','20','rfg_enum/a.lean'),
            entry('100755','blob','15','rfg_enum/tool.py'),
            entry('120000','blob','200','link'),entry('160000','commit','-','submodule'),b''],'b'*40)
        self.assertEqual(result['regular_file_blob_bytes'],35)
        self.assertEqual(result['regular_files'],2)
        self.assertEqual(result['excluded_symlinks'],1)
        self.assertEqual(result['gitlinks'],1)
        self.assertFalse(result['repository_modified'])

    def test_exact_limit_and_archive_accounting(self):
        result = inventory([entry('100644','blob',str(LIMIT),'bfs/result.zip')],'b'*40)
        self.assertTrue(result['snapshot_fits_blob_size_envelope'])
        self.assertEqual(result['archive_blob_bytes'],LIMIT)
        over = inventory([entry('100644','blob',str(LIMIT+1),'large.json')],'c'*40)
        self.assertFalse(over['snapshot_fits_blob_size_envelope'])
        self.assertEqual(over['over_limit_by_bytes'],1)


if __name__=='__main__':
    unittest.main()
