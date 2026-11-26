"""Inventory all named declarations, algorithms, unboxed jobs and document segments."""
from __future__ import annotations

import sys as _organization_sys
from pathlib import Path as _OrganizationPath
_organization_sys.path.insert(0, str(_OrganizationPath(__file__).resolve().parent))
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
from scope import DEPENDENCIES, EXTRAS, PARTIAL, PHASES, PLANS

from lnf_formal_layout import formal_root
HERE = formal_root()
REPO = HERE.parent.parent
PAPERS = {"red": "lnf_paper/reducibleloopnestingforest.tex",
          "irred": "lnf_paper/irreducibleloopnestingforest.tex"}
BINDING_INPUTS = ["dfs.py", "graph.py", "lnf/lnf_red.py", "lnf/lnf_irred.py",
    "lnf/lnf_common.py", "lnf/lnf_offline.py", "lnf/lnf_views.py", "lnf/lnf_dom.py",
    "lnf/lnf_inc_unionfind.py", "lnf/lnf_verify.py"]
CLAIMS = HERE / "claims.json"
ENV_NAMES = ("definition", "theorem", "lemma", "proposition", "corollary",
             "invariant", "contract", "conjecture", "observation", "algorithm")

def digest(data):
    return hashlib.sha256(data.encode("utf-8") if isinstance(data, str) else data).hexdigest()

def tex_comments(text):
    return re.sub(r"(?<!\\)%[^\n]*", lambda m: " " * len(m.group()), text)

def braced(text, start):
    depth = 0
    for pos in range(start, len(text)):
        if text[pos] in "{}" and (pos == 0 or text[pos-1] != "\\"):
            depth += 1 if text[pos] == "{" else -1
            if depth == 0:
                return text[start+1:pos]
    raise ValueError("Unclosed TeX brace")

def title_of(kind, body, key):
    title = re.match(r"\s*\[([^\]]*)\]", body, re.S)
    if title and kind != "algorithm":
        return " ".join(title.group(1).split())
    if kind == "algorithm":
        caption = re.search(r"\\caption(?:\[[^\]]*\])?\s*(\{)", body, re.S)
        if caption:
            return " ".join(braced(body, caption.start(1)).split())
    return key

def inventory():
    claims, sources, sections = [], {}, []
    for paper, relative in PAPERS.items():
        data = (REPO / relative).read_bytes()
        raw = data.decode("utf-8-sig")
        source = tex_comments(raw)
        lines = raw.splitlines(keepends=True)
        sources[relative] = digest(data)
        declared = set(re.findall(r"\\newtheorem\{([^}]+)\}", source))
        if declared - set(ENV_NAMES):
            raise ValueError(f"Uninventoried theorem environments: {declared-set(ENV_NAMES)}")
        if re.search(r"\\(?:input|include)\s*\{", source):
            raise ValueError("Manuscript inputs must be inventoried before inclusion")
        pattern = r"\\begin\{(" + "|".join(ENV_NAMES) + r")\}(.*?)\\end\{\1\}"
        counters = Counter()
        for match in re.finditer(pattern, source, re.S):
            kind, body = match.group(1, 2)
            labels = re.findall(r"\\label\{([^}]+)\}", body)
            if kind == "algorithm":
                labels = [s for s in labels if s.startswith("alg:")]
            if len(labels) > 1:
                raise ValueError(f"Ambiguous labels: {labels}")
            counters[kind] += not bool(labels)
            key = labels[0] if labels else f"unlabelled:{kind}:{counters[kind]}"
            block = raw[match.start():match.end()]
            proof = re.match(r"\s*\\begin\{proof\}(.*?)\\end\{proof\}", source[match.end():], re.S)
            proof_text = raw[match.end():match.end()+proof.end()] if proof else ""
            phase, target = PLANS[paper].get(key,
                ("R2" if paper == "red" else "I2",
                 "LNF." + ("Reducible." if paper == "red" else "Irreducible.")
                 + re.sub(r"[^a-zA-Z0-9]+", "_", key)))
            claims.append({"id": f"{paper}:{key}", "paper": paper, "kind": kind,
                "title": title_of(kind, body, key), "phase": phase, "source": relative,
                "line": raw.count("\n", 0, match.start())+1,
                "end_line": raw.count("\n", 0, match.end())+1,
                "source_text": block, "source_sha256": digest(block),
                "proof_sha256": digest(proof_text),
                "statement_references": sorted(set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", body))),
                "proof_references": sorted(set(re.findall(r"\\(?:eqref|ref)\{([^}]+)\}", proof_text))),
                "planned_declaration": target})
        for key, first, last, phase, kind, obligation in EXTRAS[paper]:
            if not 1 <= first <= len(lines):
                raise ValueError(f"Invalid source location: {paper}:{key}:{first}")
            last = min(last, len(lines))
            fragment = "".join(lines[first-1:last])
            claims.append({"id": f"{paper}:inline:{key}", "paper": paper, "kind": kind,
                "title": obligation, "phase": phase, "source": relative,
                "line": first, "end_line": last, "source_text": fragment,
                "source_sha256": digest(fragment), "proof_sha256": digest(""),
                "statement_references": [], "proof_references": [],
                "planned_declaration": PLANS[paper].get("inline:"+key,
                    (phase,"LNF." + ("Reducible." if paper == "red" else "Irreducible.") + key))[1]})
        start_doc = source.index(r"\begin{document}")
        end_doc = source.index(r"\end{document}") + len(r"\end{document}")
        headings = [(start_doc, "Document opening", "opening")]
        for match in re.finditer(r"\\(section|subsection|subsubsection)\*?\s*(\{)", source):
            if start_doc <= match.start() < end_doc:
                headings.append((match.start(), braced(source, match.start(2)), match.group(1)))
        headings.sort()
        for index, (start, title, level) in enumerate(headings):
            end = headings[index+1][0] if index+1 < len(headings) else end_doc
            first, last = raw.count("\n", 0, start)+1, raw.count("\n", 0, end)+1
            ids = [r["id"] for r in claims if r["paper"] == paper
                   and r["line"] <= last and r["end_line"] >= first]
            sections.append({"paper": paper, "title": title, "level": level,
                "line": first, "end_line": last, "source": relative,
                "sha256": digest(raw[start:end]), "obligations": ids,
                "review": "Completion audit must review all unboxed prose and proof steps in this segment."})
    ids = {r["id"] for r in claims}
    if len(ids) != len(claims):
        raise ValueError("Duplicate inventory identifiers")
    for row in claims:
        default = [f"{row['paper']}:{ref}" for ref in row["statement_references"]
                   if f"{row['paper']}:{ref}" in ids and f"{row['paper']}:{ref}" != row["id"]]
        row["depends_on"] = DEPENDENCIES.get(row["id"], default)
        if set(row["depends_on"]) - ids:
            raise ValueError(f"Missing dependencies for {row['id']}")
    return {"schema_version": 1, "source_date": "2026-10-03",
            "papers_sha256": sources,
            "binding_inputs_sha256": {p: digest((REPO/p).read_bytes()) for p in BINDING_INPUTS},
            "sections": sections, "claims": claims}

def new_progress(row):
    ident = row["id"]
    if ident.endswith(":lem:treepath"):
        return {"status": "verified", "proof_roots": ["LNF.tree_path"],
                "statement_review": "exact",
                "remaining": "None. Shared real-tree reachability theorem; no collapse theorem is assumed."}
    if ident in PARTIAL:
        roots, note = PARTIAL[ident]
        return {"status": "partial", "proof_roots": roots,
                "statement_review": "partial", "remaining": note}
    return {"status": "review" if row["kind"] == "review" else "open",
            "proof_roots": [], "statement_review": "pending",
            "remaining": "Prove the complete stated obligation, with all clauses and boundary cases."}

def cell(text):
    return " ".join(text.replace("|", r"\|").split())

def code(text):
    return chr(96) + text + chr(96)

def render(data):
    outputs = {}
    for paper in PAPERS:
        rows = [r for r in data["claims"] if r["paper"] == paper]
        name = "REDUCIBLE" if paper == "red" else "IRREDUCIBLE"
        counts = Counter(r["status"] for r in rows)
        lines = [f"# {name.title()} LNF proof ledger", "",
            f"Snapshot: {data['source_date']}. {len(rows)} obligations. " +
            ", ".join(f"{n} {s}" for s, n in sorted(counts.items())) + ".", "",
            "The exact statement text, attached proof hashes, source locations, planned declarations, "
            "review status and dependency edges are in [claims.json](claims.json). "
            "A planned declaration is a target, not an existing proof. "
            "Partial rows do not discharge the corresponding paper statement.", ""]
        if paper == "irred":
            lines += ["Irreducible-specific work starts after the reducible completion gate. "
                      "The verified tree-path row reuses the shared reducible foundation.", ""]
        for phase, title in PHASES[paper]:
            lines += [f"## {phase} {title}", "",
                      "| Obligation | Source | Status | Lean target |", "| --- | --- | --- | --- |"]
            for r in rows:
                if r["phase"] == phase:
                    link = f"[{r['line']}](../../{r['source']}#L{r['line']})"
                    lines.append(f"| {code(r['id'])}<br>{cell(r['title'])} | {link} | "
                                 f"{r['status']} | {code(r['planned_declaration'])} |")
            lines.append("")
        lines += ["## Checked partial results", ""]
        for r in rows:
            if r["proof_roots"]:
                lines.append(f"- {code(r['id'])}: {', '.join(map(code,r['proof_roots']))}. {r['remaining']}")
        lines += ["", "## Section coverage", "",
            "Every document segment is fingerprinted. Section coverage records where the completion "
            "audit must review unboxed prose, displays and intermediate proof claims; "
            "it does not turn prose into a checked theorem.", "",
            "| Section | Source lines | Linked obligations |", "| --- | --- | --- |"]
        for s in data["sections"]:
            if s["paper"] == paper:
                lines.append(f"| {cell(s['title'])} | {s['line']}-{s['end_line']} | {len(s['obligations'])} |")
        outputs[f"{name}_LEDGER.md"] = "\n".join(lines) + "\n"
    return outputs

def compare(data, fresh):
    errors = []
    for key in ("schema_version", "papers_sha256", "binding_inputs_sha256", "sections"):
        if data[key] != fresh[key]:
            errors.append(f"Source inventory changed: {key}; review and use --refresh.")
    old, new = ({r["id"]: r for r in d["claims"]} for d in (data, fresh))
    if old.keys() != new.keys():
        errors.append("Declaration/obligation coverage changed.")
    for ident in old.keys() & new.keys():
        r = old[ident]
        for key, value in new[ident].items():
            if r.get(key) != value:
                errors.append(f"Stale obligation {ident}: {key}")
        if r.get("status") not in {"open", "review", "partial", "verified", "evidence_checked",
                                   "out_of_scope"}:
            errors.append(f"Unknown status: {ident}")
        if r.get("status") == "out_of_scope" and "OUT_OF_SCOPE" not in r.get("remaining", ""):
            # user rulings 2026-10-22 / 2026-11-09: Python/runtime refinement rows are outside the
            # verification scope; the row must name the ruling and its pseudo-code counterpart
            errors.append(f"out_of_scope row lacks its OUT_OF_SCOPE ruling note: {ident}")
        if r.get("status") == "verified" and (
                not r.get("proof_roots") or r.get("statement_review") != "exact"):
            errors.append(f"Verified row lacks roots or exact review: {ident}")
    return errors

def completion_errors(data, job):
    papers = {"red"} if job == "reducible" else {"red","irred"}
    pending = [r["id"] for r in data["claims"] if r["paper"] in papers
               and r["status"] not in {"verified","evidence_checked","out_of_scope"}]
    return [f"{len(pending)} obligations remain: " + ", ".join(pending)] if pending else []

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    for name in ("init","refresh","render","check"):
        action.add_argument("--"+name, action="store_true")
    parser.add_argument("--require-complete", choices=("reducible","all"))
    args = parser.parse_args()
    fresh = inventory()
    if args.init:
        if CLAIMS.exists():
            raise ValueError("claims.json exists; refusing to overwrite proof progress")
        data = fresh
        for r in data["claims"]:
            r.update(new_progress(r))
    else:
        data = json.loads(CLAIMS.read_text(encoding="utf-8-sig"))
        if args.refresh:
            old = {r["id"]: r for r in data["claims"]}
            changed = {p for p in PAPERS if data["papers_sha256"][PAPERS[p]] != fresh["papers_sha256"][PAPERS[p]]}
            bindings_changed = data["binding_inputs_sha256"] != fresh["binding_inputs_sha256"]
            for r in fresh["claims"]:
                previous = old.get(r["id"])
                if previous and r["paper"] not in changed and not bindings_changed and previous["source_sha256"] == r["source_sha256"]:
                    r.update({k: previous[k] for k in ("status","proof_roots","statement_review","remaining")})
                else:
                    r.update({"status":"open","proof_roots":[],"statement_review":"pending",
                              "remaining":"Source changed; recheck statement alignment and proofs."})
            data = fresh
            print("Refreshed inventory; verification status reset for changed sources.")
    if args.init or args.refresh:
        CLAIMS.write_text(json.dumps(data,indent=2,ensure_ascii=True)+"\n",encoding="utf-8")
    errors = compare(data,fresh)
    for name, content in render(data).items():
        target = HERE/name
        if args.init or args.refresh or args.render:
            target.write_text(content,encoding="utf-8")
        elif not target.exists() or target.read_text(encoding="utf-8") != content:
            errors.append(f"Stale generated ledger: {name}; use --render.")
    if args.require_complete:
        errors += completion_errors(data,args.require_complete)
    for p in PAPERS:
        rows = [r for r in data["claims"] if r["paper"] == p]
        named = sum(":inline:" not in r["id"] for r in rows)
        print(f"{p}: {named} source declarations/algorithms, {len(rows)-named} unboxed obligations; "
              f"{dict(Counter(r['status'] for r in rows))}")
    if errors:
        for error in errors:
            print(error,file=sys.stderr)
        return 1
    print("Inventory and ledgers agree. This is not a paper-completion verdict.")
    return 0

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError,KeyError,OSError) as error:
        print(error,file=sys.stderr)
        raise SystemExit(1)
