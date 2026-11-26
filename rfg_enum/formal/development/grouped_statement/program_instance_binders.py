"""Preserve inherited finite-instance parameters when a proof becomes a hole.

Lean may retain a section instance used in the original proof but omit it
from a replacement `by sorry`. Put that same parameter in the declaration
header explicitly. Computational definitions and proof hypotheses are not
changed; the official Comparator must still accept the exact compiled type.
"""
import re


def preserve_finite_instance_parameters(value: str, context: str) -> str:
    heading = re.search(r'\binstance\s+([^\s(:{\[]+)', value)
    if heading is None:
        return value
    depth = 0
    boundary = None
    for index in range(heading.end(), len(value)):
        char = value[index]
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth -= 1
        elif char == ':' and depth == 0:
            boundary = index
            break
    if boundary is None:
        raise ValueError('No type boundary in an instance declaration')
    prefix = value[:boundary]
    tokens = set(re.findall(r'\w+', value))
    missing = []
    for variable in re.findall(r'\[\s*Finite\s+(\w+)\s*\]', context):
        payload = 'Finite '+variable
        explicit = re.search(r'\[\s*(?:\w+\s*:\s*)?Finite\s+'+re.escape(variable)+r'\s*\]', prefix)
        if variable in tokens and not explicit and payload not in missing:
            missing.append(payload)
    if not missing:
        return value
    parameters = ''.join(' ['+payload+']' for payload in missing)
    return value[:heading.end()]+parameters+value[heading.end():]
