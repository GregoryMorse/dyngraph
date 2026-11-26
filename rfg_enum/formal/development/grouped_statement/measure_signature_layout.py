"""Review standard-width signatures without touching mathematical bodies.

This diagnostic keeps declaration separation and every RHS line. It merely
undoes the unconditional extra line between generated parameters and the
original signature. It is not an acceptance or a statement-scope change.
"""
from pathlib import Path
import json
import re

from prune_proof_slot_helpers import spans

ROOT = Path(__file__).resolve().parent


def signature_end(source):
    depth = 0
    for index, char in enumerate(source):
        if char in "({[":
            depth += 1
        elif char in ")}]":
            depth -= 1
        elif depth == 0 and source[index:index + 2] == ":=":
            return index
    return None


def layout(source, width=100):
    if source.startswith(("inductive ", "structure ", "class ")):
        return source
    end = signature_end(source)
    if end is None:
        return source
    head, body = source[:end], source[end:]
    lines = head.rstrip().splitlines()
    # Preserve theorem/definition result layout. Join parameter continuation
    # lines only; all proposition continuations stay on their original lines.
    result = [lines[0]]
    in_parameters = True
    for line in lines[1:]:
        continuation = line.strip()
        if in_parameters and continuation.startswith(("(", "{", "[")):
            if len(result[-1] + " " + continuation) <= width:
                result[-1] += " " + continuation
            else:
                result.append(line)
        else:
            in_parameters = False
            result.append(line)
    return "\n".join(result) + " " + body


def main():
    source = (ROOT / "principal_core/PrincipalCoreChallenge.lean").read_text(encoding="utf-8")
    candidate = source
    declarations = spans(source)
    changed = []
    for name, (begin, end, value) in sorted(declarations.items(), key=lambda item: item[1][0], reverse=True):
        revised = layout(value)
        if revised != value:
            candidate = candidate[:begin] + revised + candidate[end:]
            changed.append(name)
    print(json.dumps({"original_lines": len(source.splitlines()),
                      "standard_width_signature_lines": len(candidate.splitlines()),
                      "changed_signatures": len(changed),
                      "mathematical_bodies_or_proposition_lines_joined": False}, indent=2))


if __name__ == "__main__":
    main()
