"""Generate formalization.yaml (Palomar schema v0.4) from claims.json, errata/errata.json and evidence/X10/modules.tsv.

python formal/tools/gen_yaml.py --write     regenerate formal/formalization.yaml
python formal/tools/gen_yaml.py --check     fail unless the file is the generated text and passes the validation below

Validation = a Python port of palomar_reference/validate-formalization.rb: version v0.4, license Apache-2.0 (the registry
requires it; the licence is a user decision, see HANDOFF), a nonempty description of at most 10000 characters, and no TEMPLATE
sentinel anywhere. The JSON schema of the registry is not available offline, so the field set follows the template.
"""
import json
import re
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]  # formal/
REPO = ROOT.parent  # sccreach/
MODULES = REPO / "evidence/X10/modules.tsv"
REVIEW_STATUS = "self-audited by the formalizing agent (audit/FIDELITY_AUDIT.md); no independent or human reviewer yet"
REVIEW_NOTES = (
    "Every claim of the paper (157) is classified; every erratum (29) is confirmed by a Lean theorem or an audit file. "
    "The 22 headline statements of Challenge.lean were audited for fidelity and non-vacuity (audit/FIDELITY_AUDIT.md); the audit "
    "found three vacuity gaps, now closed by witness theorems. The audit was done in the session that built the development, "
    "so it is not independent. Comparator (con-ron, nanoda, Lean kernel) accepts the Solution (formal/PALOMAR_NOTES.md, "
    "evidence/R45). Nobody outside the project, and not the second author of the paper, has reviewed the statements."
)


def headlines():
    s = (ROOT / "tools/gen_challenge.py").read_text(encoding="utf-8")
    return re.findall(r'^    \("([a-zA-Z_]+)",\n     "(.*?)",\n', s, re.M | re.S)


def build():
    claims = json.loads((REPO / "claims.json").read_text(encoding="utf-8"))["claims"]
    errata = json.loads((REPO / "errata/errata.json").read_text(encoding="utf-8"))["errata"]
    mod = dict(l.rstrip("\n").split("\t") for l in MODULES.read_text(encoding="utf-8").splitlines() if "\t" in l)
    cnt = {}
    for c in claims:
        cnt[c["status"]] = cnt.get(c["status"], 0) + 1
    div = []
    for e in errata:
        ev = e["evidence"]
        where = []
        if ev.get("lean"):
            where.append("Lean: " + ", ".join(t.replace("SccReach.", "") for t in ev["lean"]))
        if ev.get("audit"):
            where.append("audit: " + ev["audit"])
        div.append(f"{e['id']} ({e['status']}, {e['severity']}): {e['title']}. Published: \"{e['published_text'][:150]}\". "
                   f"Correction formalized: {e['correction']} [{'; '.join(where)}]")
    divergences = (
        "The formalization follows the published paper (AMI 63, 2026, 88-106), not the released Python code, and it formalizes "
        "the CORRECTED statements where the printed ones are false or ill-defined. Every correction is an erratum with a Lean "
        "theorem or an audit file (errata/errata.json, errata/sccreach_errata.pdf):\n" + "\n".join("- " + d for d in div) +
        "\nReleased implementation: the transcribed Python (sccreach.py) is verified by Lean machines (rounds X01-X09): insertion with "
        "pruning, single-edge and batch deletion (worklist and memoised-DFS machines, DecRunM, DecRunB), the iterative Nuutila "
        "loop (X07), union by rank (X05) and the closure reduction (X06); the released batch insertion do_inc_batch_reach_scc is incorrect (E28) and its minimal repair "
        "(repository sccreach.py, X19) is proved correct, total and costed (IncRunB, IncRunBC). Trust gap: the Python text is transcribed into Lean by hand (no deep embedding of Python), so the match between "
        "sccreach.py and the Lean machines rests on the transcription, differential tests and audit/IMPLEMENTATION_DIVERGENCE.md. "
        "Not formalized: the experiments and their timings (audit/EMPIRICAL_AUDIT.md), the literature review "
        "(audit/CITATION_AUDIT.md). Costs are proved in the explicit cost model (doc/COST_MODEL.md): the inverse-Ackermann bound, the "
        "union-find and reverse-index costs and the all-sources closure (X11-X14), the work of the Nuutila oracle and the decremental "
        "batch cost (X18); the released nuutila_reach_scc merge loop was quadratic (E29) and the repository sccreach.py carries the one-line "
        "fix. Informal claims (40) are recorded with a rationale and not formalized.")
    stm = []
    for name, doc in headlines():
        stm.append({
            "source": "Headline statement (" + " ".join(doc.split())[:200] + ")",
            "lean": "SccReach.Headline." + name,
            "module": "Solution",
            "status": "proved (corrected statement where an erratum is cited)",
            "note": "Stated in Challenge.lean with this name; proved in Solution.lean from the development.",
        })
    for c in claims:
        if not c.get("lean"):
            continue
        first = c["lean"][0]
        note = "Claim " + c["id"] + " (" + c["class"] + ")."
        if len(c["lean"]) > 1:
            note += " Further declarations: " + ", ".join(t.replace("SccReach.", "") for t in c["lean"][1:]) + "."
        if c["errata"]:
            note += " Errata: " + ", ".join(c["errata"]) + "."
        stm.append({
            "source": f"{c['id']}, {c['section']}, p. {c['page']}: " + " ".join(c["quote"].split())[:160],
            "lean": first,
            "module": mod.get(first, "unknown"),
            "status": c["status"],
            "note": note,
        })
    doc = {
        "version": "v0.4",
        "project": {
            "name": "sccreach: fully dynamic strong connectivity and reachability",
            "description": (
                "A core-only Lean 4 formalization of the algorithms of Morse and Kozsik, Fully Dynamic Strong Connectivity and "
                "Reachability in Digraphs (AMI 63, 2026). The incremental algorithm (union-find merging of SCCs with "
                "reachability propagation) and the decremental algorithm (local recomputation of an SCC with Nuutila's "
                "algorithm, modelled as an oracle with a specification) are relations between states; a state is valid when "
                "its root map, SCC sets and reach sets are exactly those of the graph. The development proves that every run "
                "keeps the state valid and that runs exist, that queries are correct and constant-time in the root-array model, "
                "that the whole dynamic algorithm is correct after every prefix of an update sequence, the corrected cost "
                "bounds (insertion and deletion upper bounds in a frozen cost model) and lower-bound families, the storage "
                "maxima, the batching lemmas of Appendix B, the random-graph lemmas of Appendix C, and refutes the printed "
                "statements that are false (a stuck selection, a missing propagation, an exponential visited test, an "
                "unsatisfiable definition of trivial SCC, a deletion bound that does not hold). Each correction is recorded as "
                "an erratum with Lean evidence."),
            "authors": ["Gregory Morse"],
            "license": "Apache-2.0",
            "responsible_maintainers": ["Gregory Morse"],
        },
        "classification": {"arxiv": ["cs.DS", "cs.LO"], "msc2020": ["68R10", "68W27", "05C20", "05C85", "68Q25"]},
        "sources": [{
            "title": "Fully Dynamic Strong Connectivity and Reachability in Digraphs",
            "authors": ["Gregory Morse", "Tamás Kozsik"],
            "id": "doi:10.33039/ami.2026.06.002",
            "type": "paper",
            "location": "Annales Mathematicae et Informaticae 63 (2026) 88-106",
            "relationship": "formalizes",
            "note": ("The formalization corrects the statements that are false as printed (see fidelity.divergences). The first "
                     "author of the paper is the author of this formalization; the second author was not consulted."),
            "license": "unknown",
            "author_endorsement": "participated",
        }],
        "status": {
            "scope": (
                "Formalized: the specification (digraphs, SCCs, reachability, the state and its invariant), Algorithms 1 and 2 as "
                "relations in the printed and corrected forms, correctness and existence of runs, the dynamic theorem over update "
                "sequences, the union-find refinement, the cost model and the corrected upper and lower bounds, the storage "
                "results, the Appendix A example by kernel evaluation, and the lemmas of Appendices B and C. Released implementation: transcribed Lean machines "
                "prove the released insertion, deletion, batch deletion and iterative Nuutila correct (X01-X09), refute the released batch "
                "insertion (E28) and prove its minimal repair correct and costed (X19); the Python-to-Lean transcription is by hand. Not formalized: the experiments and the literature review. "
                "Where the paper is wrong the corrected statement is formalized and the printed "
                "one is refuted, as listed in fidelity.divergences. Nothing is assumed: the project is core-only and has no "
                "axioms beyond propext, Classical.choice and Quot.sound."),
            "sorry_count": 0,
            "sorry_in_definitions": 0,
            "axioms": [],
        },
        "automation": {
            "methods": [{
                "method": "agent",
                "models": ["Claude Sonnet 5.5 (Anthropic)"],
                "framework": "Claude Code",
                "tool_setup": ("Claude Code agent sessions driving Lean 4.35.0-rc3 (core only, no Mathlib), lake, Comparator "
                               "with the bundled con-ron and nanoda kernels, and Python tooling for the claim and erratum ledgers "
                               "(sccreach/tools). One round per session step under a ledger gate; proofs built through a "
                               "memory-guarded runner."),
                "cost": {"wall_time": "about 50 rounds over several agent sessions (not timed)", "spend_usd": "not tracked",
                         "hardware": "local Windows machine (2 GB RAM cap per job) and a Linux server for Comparator"},
                "prompting_notes": ("The user asked for all rounds of the plan to be done in sequence; the plan, claim ledger "
                                    "and erratum ledger drive the work."),
            }],
            "spend_usd": "not tracked",
            "notes": ("Planning, definitions, proofs, ledgers and documents were produced by the agent under the human author's "
                      "plan and review of the plan; the statements in Challenge.lean are the part for a human to audit."),
        },
        "fidelity": {"divergences": divergences},
        "review": {"status": REVIEW_STATUS, "reviewers": ["none"], "notes": REVIEW_NOTES},
        "alignment": {"namespace": "SccReach", "statements": stm},
        "acknowledgements": ("Lean 4 and its core library, the Comparator tool and its bundled kernels, the Palomar registry "
                             "template, and the authors of the published paper."),
    }
    head = ("# yaml-language-server: $schema=https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/"
            "formalization.schema.json\n# Generated by formal/tools/gen_yaml.py; do not edit by hand.\n")
    text = head + yaml.safe_dump(doc, sort_keys=False, allow_unicode=True, width=118, default_flow_style=False)
    return text, cnt


def validate(text):
    errs = []
    d = yaml.safe_load(text)
    if d.get("version") != "v0.4":
        errs.append("version")
    if d["project"].get("license") != "Apache-2.0":
        errs.append("license")
    desc = d["project"].get("description")
    if not (isinstance(desc, str) and desc.strip() and len(desc.strip()) <= 10000):
        errs.append("description")
    for sec in ("project", "classification", "automation", "review"):
        if not isinstance(d.get(sec), dict):
            errs.append("section " + sec)

    def walk(v, path):
        if isinstance(v, dict):
            for k, x in v.items():
                walk(x, f"{path}.{k}")
        elif isinstance(v, list):
            for i, x in enumerate(v):
                walk(x, f"{path}[{i}]")
        elif isinstance(v, str) and re.match(r"\s*TEMPLATE(:|$)", v):
            errs.append("TEMPLATE at " + path)
    walk(d, "$")
    if not (1 <= len(d["classification"]["arxiv"]) <= 2 and 1 <= len(d["classification"]["msc2020"]) <= 8):
        errs.append("classification counts")
    for s in d["alignment"]["statements"]:
        if s["module"] == "unknown":
            errs.append("module unknown for " + s["lean"])
    return errs


def main():
    text, cnt = build()
    errs = validate(text)
    target = ROOT / "formalization.yaml"
    if "--write" in sys.argv:
        target.write_text(text, encoding="utf-8", newline="\n")
        print("wrote", target, len(text), "bytes; statements:", text.count("\n    lean:") + text.count("\n  - lean:"), "claims:", cnt)
    if "--check" in sys.argv:
        if not target.exists() or target.read_text(encoding="utf-8") != text:
            errs.append("formalization.yaml differs from the generated text")
    for e in errs:
        print("FAIL", e)
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main())
