"""Inventory every explicit declaration in all current Challenge namespaces.

Unlike the historical single-region layout helper, this scans repeated
Formal/Statement regions. The independent Lean module/data audits remain
authoritative; this is source-inventory bookkeeping, not a proof checker.
"""
import re

NAMESPACE = re.compile(r'(?m)^namespace ReducibleFlow\.(Formal|Statement)\s*$')
DECLARATION = re.compile(r'(?m)^(?:noncomputable )?'
    r'(def|abbrev|theorem|instance|class|structure|inductive)\s+([^\s({:]+)')


def source_declarations(text):
    result = {}
    for namespace in NAMESPACE.finditer(text):
        prefix = 'ReducibleFlow.' + namespace[1] + '.'
        closing = 'end ReducibleFlow.' + namespace[1]
        end = re.search(r'(?m)^' + re.escape(closing) + r'\s*$', text[namespace.end():])
        if end is None:
            raise ValueError('Unclosed source namespace: ' + prefix)
        body = text[namespace.end():namespace.end() + end.start()]
        for declaration in DECLARATION.finditer(body):
            name = prefix + declaration[2]
            if name in result:
                raise ValueError('Duplicated source declaration: ' + name)
            result[name] = declaration[1]
    if not result:
        raise ValueError('Empty Challenge declaration inventory')
    return result
