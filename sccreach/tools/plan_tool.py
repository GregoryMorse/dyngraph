"""Validate and render the sccreach ledgers.

ROUND_PLAN.json, claims.json and errata/errata.json are the sources of truth;
PLAN_ROUNDS.md, CLAIMS.md and errata/ERRATA.md are generated views.

Usage:
  python -I sccreach/tools/plan_tool.py --check            # validate cross-references
  python -I sccreach/tools/plan_tool.py --check --render   # validate, then regenerate views
  python -I sccreach/tools/plan_tool.py --check --closure  # also require full closure (R43+)
"""
import argparse
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import quotes  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
ROUND_STATUS = {"todo", "active", "done", "blocked", "split", "optional"}
OPEN_ERRATA = {"candidate", "candidate-prechecked", "confirmed-computational"}


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def check(plan, claims, errata, closure):
    errors, warnings = [], []
    rounds = plan["rounds"] + plan.get("optional_rounds", [])
    order = {r["id"]: i for i, r in enumerate(rounds)}
    if len(order) != len(rounds):
        errors.append("duplicate round ids")
    for r in rounds:
        if r["status"] not in ROUND_STATUS:
            errors.append(f"{r['id']}: bad status {r['status']}")
        if r.get("phase") not in plan["phases"]:
            errors.append(f"{r['id']}: unknown phase {r.get('phase')}")
        for dep in r.get("depends_on", []):
            if dep not in order:
                errors.append(f"{r['id']}: unknown dependency {dep}")
            elif order[dep] >= order[r["id"]]:
                errors.append(f"{r['id']}: depends on later round {dep}")
            elif r["status"] in {"active", "done"} and next(x for x in rounds if x["id"] == dep)["status"] not in {"done", "split"}:
                errors.append(f"{r['id']} is {r['status']} but dependency {dep} is not done")
        for gate in r.get("gate", []):
            if gate.isupper() and gate not in plan["gate_templates"]:
                errors.append(f"{r['id']}: unknown gate template {gate}")
    current = plan.get("current_round")
    if current not in order and not (current == "none" and all(r["status"] in ("done", "split") for r in plan["rounds"])):
        errors.append(f"current_round {current} does not exist")

    claim_classes = set(claims["class_values"])
    claim_status = {"open"} | set(claims["terminal_status_values"])
    errata_ids = {e["id"] for e in errata["errata"]}
    if len(errata_ids) != len(errata["errata"]):
        errors.append("duplicate erratum ids")
    tex = quotes.norm((ROOT / "source/journal_tex/icaiincreachsccfullpaperfinal.tex").read_text(encoding="utf-8"))
    seen = set()
    for c in claims["claims"]:
        for frag in quotes.missing_fragments(c["quote"], tex):
            errors.append(f"{c['id']}: quote fragment not in the journal TeX: {frag[:60]!r}")
        if c["page"] is None and not c["id"].startswith("IMP-"):
            errors.append(f"{c['id']}: no page")
        if not c.get("target"):
            errors.append(f"{c['id']}: no target")
        if c["id"] in seen:
            errors.append(f"duplicate claim id {c['id']}")
        seen.add(c["id"])
        if c["class"] not in claim_classes:
            errors.append(f"{c['id']}: bad class {c['class']}")
        if c["status"] not in claim_status:
            errors.append(f"{c['id']}: bad status {c['status']}")
        if not c["rounds"]:
            errors.append(f"{c['id']}: no rounds")
        for r in c["rounds"]:
            if r not in order:
                errors.append(f"{c['id']}: unknown round {r}")
        for e in c["errata"]:
            if e not in errata_ids:
                errors.append(f"{c['id']}: unknown erratum {e}")
        if closure and c["status"] == "open":
            errors.append(f"closure: claim {c['id']} still open")

    referenced = {e for c in claims["claims"] for e in c["errata"]}
    for e in errata["errata"]:
        if e["severity"] not in errata["severity_values"]:
            errors.append(f"{e['id']}: bad severity")
        if e["status"] not in errata["status_values"]:
            errors.append(f"{e['id']}: bad status {e['status']}")
        for r in e["evidence"]["rounds"]:
            if r not in order:
                errors.append(f"{e['id']}: unknown round {r}")
        if e["id"] not in referenced:
            warnings.append(f"{e['id']} is not linked from any claim")
        if closure and e["status"] in OPEN_ERRATA:
            errors.append(f"closure: erratum {e['id']} is {e['status']}")
    return errors, warnings


def claims_by_round(claims):
    out = defaultdict(list)
    for c in claims["claims"]:
        for r in c["rounds"]:
            out[r].append(c["id"])
    return out


def errata_by_round(errata):
    out = defaultdict(list)
    for e in errata["errata"]:
        for r in e["evidence"]["rounds"]:
            out[r].append(e["id"])
    return out


def render_rounds(plan, claims, errata):
    cb, eb = claims_by_round(claims), errata_by_round(errata)
    lines = [
        "# Round-by-round plan (generated)",
        "",
        "Generated from `ROUND_PLAN.json` by `tools/plan_tool.py --render`; do not edit by hand.",
        f"Current round: **{plan['current_round']}**. Gate templates are listed at the end.",
        "",
    ]
    by_phase = defaultdict(list)
    for r in plan["rounds"] + plan.get("optional_rounds", []):
        by_phase[r["phase"]].append(r)
    for phase, name in plan["phases"].items():
        if not by_phase[phase]:
            continue
        lines += [f"## {phase} - {name}", ""]
        for r in by_phase[phase]:
            lines.append(f"### {r['id']} - {r['title']} [{r['status']}]")
            lines.append("")
            lines.append(f"**Objective.** {r['objective']}")
            lines.append("")
            if r.get("steps"):
                lines += [f"{i}. {s}" for i, s in enumerate(r["steps"], 1)]
                lines.append("")
            meta = []
            if r.get("deliverables"):
                meta.append("**Deliverables:** " + ", ".join(f"`{d}`" for d in r["deliverables"]))
            if r.get("gate"):
                meta.append("**Gate:** " + "; ".join(r["gate"]))
            meta.append("**Depends on:** " + (", ".join(r.get("depends_on", [])) or "-"))
            if r.get("evidence"):
                meta.append(f"**Evidence class:** {r['evidence']}; **host:** {r.get('host', '-')}")
            if cb.get(r["id"]):
                meta.append("**Claims:** " + ", ".join(cb[r["id"]]))
            if eb.get(r["id"]):
                meta.append("**Errata:** " + ", ".join(eb[r["id"]]))
            lines += [f"- {m}" for m in meta]
            lines.append("")
    lines += ["## Gate templates", ""]
    lines += [f"- **{k}**: `{v}`" for k, v in plan["gate_templates"].items()]
    lines.append("")
    return "\n".join(lines)


def render_claims(claims):
    counts = Counter(c["class"] for c in claims["claims"])
    status = Counter(c["status"] for c in claims["claims"])
    lines = [
        "# Claim inventory (generated)",
        "",
        "Generated from `claims.json`; do not edit by hand. Target: " + claims["target"] + ".",
        "",
        "| Class | Meaning | Count |",
        "|---|---|---|",
    ]
    lines += [f"| {k} | {v} | {counts.get(k, 0)} |" for k, v in claims["class_values"].items()]
    lines += ["", "Status: " + ", ".join(f"{k} {v}" for k, v in sorted(status.items())), ""]
    lines += ["| ID | p. | Class | Status | Quote | Lean target / artifact | Rounds | Errata |", "|---|---|---|---|---|---|---|---|"]
    for c in claims["claims"]:
        quote = c["quote"].replace("|", "\\|")
        if len(quote) > 110:
            quote = quote[:107] + "..."
        target = c["target"].replace("|", "\\|")
        lines.append(f"| {c['id']} | {c['page'] or '-'} | {c['class']} | {c['status']} | {quote} | {target} | "
                     f"{', '.join(c['rounds'])} | {', '.join(c['errata']) or '-'} |")
    lines.append("")
    return "\n".join(lines)


def evidence_text(ev):
    if ev.get("planning"):
        return ev["planning"]
    if ev.get("lean"):
        return "Lean: " + ", ".join(ev["lean"]) + "."
    return "Files: " + ", ".join(ev.get("files", [])) + "."


def render_errata(errata):
    lines = [
        "# Errata ledger (generated)",
        "",
        "Generated from `errata/errata.json`; do not edit by hand. Paper: " + errata["paper"] + ".",
        "",
        "| ID | Severity | Status | p. | Title | Rounds |",
        "|---|---|---|---|---|---|",
    ]
    for e in errata["errata"]:
        lines.append(f"| {e['id']} | {e['severity']} | {e['status']} | {e['location']['page']} | {e['title']} | "
                     f"{', '.join(e['evidence']['rounds'])} |")
    lines.append("")
    for e in errata["errata"]:
        lines += [
            f"## {e['id']} - {e['title']}",
            "",
            f"*{e['severity']}; {e['status']}; p. {e['location']['page']}, {e['location']['where']}*",
            "",
            f"> {e['published_text']}",
            "",
            f"**Problem.** {e['problem']}",
            "",
            f"**Correction.** {e['correction']}",
            "",
            f"**Evidence.** {evidence_text(e['evidence'])} (confirming rounds: {', '.join(e['evidence']['rounds'])})",
            "",
        ]
    lines += ["## Status legend", ""] + [f"- **{k}**: {v}" for k, v in errata["status_values"].items()] + [""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--render", action="store_true")
    parser.add_argument("--closure", action="store_true")
    args = parser.parse_args()
    plan, claims, errata = load("ROUND_PLAN.json"), load("claims.json"), load("errata/errata.json")
    errors, warnings = check(plan, claims, errata, args.closure)
    for w in warnings:
        print("warning:", w)
    if errors:
        for e in errors:
            print("ERROR:", e)
        return 1
    if args.render:
        (ROOT / "PLAN_ROUNDS.md").write_text(render_rounds(plan, claims, errata), encoding="utf-8")
        (ROOT / "CLAIMS.md").write_text(render_claims(claims), encoding="utf-8")
        (ROOT / "errata" / "ERRATA.md").write_text(render_errata(errata), encoding="utf-8")
    n_rounds = len(plan["rounds"])
    print(f"ledgers OK: {n_rounds} rounds (+{len(plan.get('optional_rounds', []))} optional), "
          f"{len(claims['claims'])} claims, {len(errata['errata'])} errata"
          + ("; views rendered" if args.render else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
