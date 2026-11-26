"""Preserve complete printed types, including Lean's leading @ on implicit APIs."""
from public_report_index import TYPE_HEADER


def index_type_blocks(text):
    headers=list(TYPE_HEADER.finditer(text))
    blocks={}
    for i,header in enumerate(headers):
        end=headers[i+1].start() if i+1<len(headers) else len(text)
        blocks.setdefault(header[1],[]).append(text[header.start():end].rstrip())
    return blocks
