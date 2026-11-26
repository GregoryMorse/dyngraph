    originalUf=(REPO/'lnf/lnf_inc_unionfind.py').read_bytes()
    ufSource=(FORMAL/'corrected/uf_rejection_v1/lnf_inc_unionfind.py').read_bytes()
    require(hashlib.sha256(originalUf).hexdigest()=='6ecfa080b262dcc29ca050844768f8354a5ffd6f7a69c9b959bcda59a5689d50','Original UF source changed')
    require(hashlib.sha256(ufSource).hexdigest()=='9e7ce5cc5b0416ab1eb4c99b8be6f0a9db503a8daad0e7fd49e17927f9583a96','Prepared UF correction changed')
    cls=next(n for n in ast.parse(ufSource).body if isinstance(n,ast.ClassDef) and n.name=='UFHybridLNF')
    insertion=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='insert_edge')
    registrationStatements=ast.parse('saved = _snapshot_uf_insertion(self)\nnewly_added = list(dict.fromkeys(n for n in (x, y) if n not in self.succ))\nhad_succ = x in self.succ and y in self.succ[x]\nhad_pred = y in self.pred and x in self.pred[y]\nfor n in newly_added: self.add_node(n)').body
    require([digest(n) for n in insertion.body[1:6]]==[digest(n) for n in registrationStatements],'Exact UF capture/guard/registration order changed')
