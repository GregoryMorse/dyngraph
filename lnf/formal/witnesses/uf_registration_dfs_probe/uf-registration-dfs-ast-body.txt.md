    candidateStatements=ast.parse('self.succ[x].add(y)\nself.pred[y].add(x)\ndfs.do_inc_add_edge_dfs(self.succ, self.dfs_tree, self.dfs_int, self.dfs_revint, x, y)').body
    require([digest(n) for n in insertion.body[6:9]]==[digest(n) for n in candidateStatements],'Exact UF paired add/incremental DFS call order changed')
    reusedProofs=['SourceDfsSnapshotProbeStatements','SourceDfsSnapshotInsertionPending','SourceDfsSnapshotInsertionBody','SourceDfsSnapshotInsertionRun']
