"""R08: record verdicts for the EMPIRICAL claims, update errata, write audit/EMPIRICAL_AUDIT.md."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ev = json.loads((ROOT / "evidence/R08/empirical_audit.json").read_text(encoding="utf-8"))
t3, t1, t2 = ev["tables"]["data3.csv"], ev["tables"]["data.csv"], ev["tables"]["data2.csv"]
cc = ev["cfg_counts"]

verdicts = {
    "EXP-1": ("consistent", "nuutilaReachSCC in sccreach.py is iterative (explicit stack of (v, w, iterator) triples, no recursion) and handles self-loops (is_self_loop). Hardware and 'carefully optimized' are not checkable.", []),
    "EXP-2": ("imprecise", "The repository contains sccreach.py, graph.py and test.py (test.scc_timing calls timing_dyn_scc_reach). As committed, experiment 2 cannot run: get_real_cfgs returns a list of edge lists and timing_dyn_scc_reach does results[c] with c such a list (TypeError: unhashable type 'list', demonstrated). Experiments 0 and 1 are runnable. See E27.", ["E27"]),
    "EXP-3": ("imprecise", "The paper's counts equal the number of .gdl files per directory, which includes calls.gdl: sendmail 1599 files / 1598 func_ files, smbd 799/798, vsftpd 705/704, explorer.exe 11703/11702, kernel32.dll 2533/2532, user32.dll 2651/2650. The function counts are one less. See E26.", ["E26"]),
    "EXP-4": ("verified", f"Embedded tables: Inc < COL and Dec < COL in {t3['rows']}/{t3['rows']}, {t1['rows']}/{t1['rows']}, {t2['rows']}/{t2['rows']} rows (real, random, locality); Dec > Inc on every row of all three tables. 'Inc slower than single offline' holds on all rows except n = 2..5 of the real-CFG table (E24).", ["E24"]),
    "EXP-5": ("verified-qualified", f"Inc/OL ratio: real CFGs {t3['Inc/OL_min_max']} (log-log slope vs n {t3['slope_log(Inc/OL)_vs_log(n)']}), random {t1['Inc/OL_min_max']} (slope {t1['slope_log(Inc/OL)_vs_log(n)']}), locality {t2['Inc/OL_min_max']} (slope {t2['slope_log(Inc/OL)_vs_log(n)']}). 'About a constant' holds only roughly for the random graphs; Dec/OL grows with slope {t1['slope_log(Dec/OL)_vs_log(n)']} (random), {t2['slope_log(Dec/OL)_vs_log(n)']} (locality), {t3['slope_log(Dec/OL)_vs_log(n)']} (real), consistent with 'roughly a2 n'. Timing data are not reproducible exactly; no rerun was made.", []),
    "APC-1": ("verified", "graph.random_digraph draws source from the set of vertices already reached (starting with 1) and rejects pairs already in edgeset, so the n^2/2 edges are distinct and connectivity is maintained; self-loops are allowed (457 of 466 sampled graphs contain one). 466 sample graphs: all have floor(n^2/2) distinct edges and a non-trivial SCC. The reverse-order deletion is performed in graph.timing_test (not re-read here beyond the signature).", ["E25"]),
    "IMP-3": ("consistent", "Same as EXP-2: the repository exists with the named files.", ["E27"]),
    "EXP-7": ("not-verifiable", "A qualitative reading of the tables: Dec/OL is largest for the random graphs (up to about 1690x) which have many large components, and smaller for locality graphs; consistent but an interpretation. No rerun.", []),
    "EXP-8": ("consistent", "cfgs/ holds GDL files with calls.gdl and func_*.gdl in unsanitized and *_sanitized directories for the six programs; get_real_cfgs reads the unsanitized directories. IDA export itself is not checked.", ["E26"]),
}

claims = json.loads((ROOT / "claims.json").read_text(encoding="utf-8"))
cl = claims["claims"] if isinstance(claims, dict) else claims
for c in cl:
    if c["id"] in verdicts:
        c["status"] = "audited"
        c["audit_verdict"] = verdicts[c["id"]][0]
        if "R08" not in c["rounds"]:
            c["rounds"].append("R08")
        for e in verdicts[c["id"]][2]:
            if e not in c["errata"]:
                c["errata"].append(e)
(ROOT / "claims.json").write_text(json.dumps(claims, indent=2, ensure_ascii=False), encoding="utf-8")

er = json.loads((ROOT / "errata/errata.json").read_text(encoding="utf-8"))
for e in er["errata"]:
    if e["id"] == "E24":
        e["status"] = "confirmed-computational"
        e["evidence"] = {"planning": "evidence/planning/datacheck.py", "rounds": ["R08"], "files": ["evidence/R08/empirical_audit.json", "ref/empirical_audit.py"]}
    if e["id"] == "E25":
        e["status"] = "confirmed-audit"
        e["problem"] = ("Any digraph with more than n(n-1)/2 distinct edges has a cycle or a self-loop, and floor(n^2/2) > n(n-1)/2 for n >= 2, so the claim "
                        "holds when the edges are distinct. The released random_digraph rejects repeated pairs (edgeset), so they are distinct; the paper does not say so, "
                        "and self-loops count as non-trivial SCCs here. (For n = 1 there are no edges.)")
        e["correction"] = "State that the n^2/2 edges are distinct and that a self-loop counts as a non-trivial SCC (and n >= 2)."
        e["evidence"] = {"rounds": ["R08"], "files": ["evidence/R08/empirical_audit.json", "ref/empirical_audit.py"]}
if not any(e["id"] == "E26" for e in er["errata"]):
    er["errata"].append({
        "id": "E26", "severity": "minor",
        "title": "Function counts in Section 5 include calls.gdl",
        "location": {"page": 98, "where": "Section 5, real control flow graphs"},
        "published_text": "sendmail (1,599 functions), smbd (799), and vsftpd (705) ... explorer.exe (11,703), kernel32.dll (2,533), and user32.dll (2,651)",
        "problem": "The numbers equal the .gdl file counts of cfgs/<program>, which include the call graph calls.gdl; the function (func_*.gdl) counts are 1598, 798, 704, 11702, 2532, 2650. Moreover get_real_cfgs keeps only graphs with at least one edge and non-numeric node names are rejected.",
        "correction": "State the counts as 1,598, 798, 704, 11,702, 2,532 and 2,650 functions (or 'files').",
        "evidence": {"rounds": ["R08"], "files": ["evidence/R08/empirical_audit.json"]},
        "status": "confirmed-audit"})
if not any(e["id"] == "E27" for e in er["errata"]):
    er["errata"].append({
        "id": "E27", "severity": "minor",
        "title": "Released benchmark harness cannot run the real-CFG experiment",
        "location": {"page": 98, "where": "Section 5 / released repository"},
        "published_text": "The public Git repository contains the Python 3 implementation, including sccreach.py, the test.py benchmarking harness",
        "problem": "timing_dyn_scc_reach stores results[c] where c is a list of edges in experiment 2, which raises TypeError: unhashable type 'list'. The figure data therefore come from an earlier or modified harness.",
        "correction": "Key the results by index or graph size; artifact note, not a mathematical erratum.",
        "evidence": {"rounds": ["R08"], "files": ["evidence/R08/empirical_audit.json"]},
        "status": "confirmed-audit"})
(ROOT / "errata/errata.json").write_text(json.dumps(er, indent=2, ensure_ascii=False), encoding="utf-8")

md = ["# Empirical audit (R08)", "",
      "Evidence level: computational for the table checks, audit for the rest. Tool: `ref/empirical_audit.py` (output `evidence/R08/empirical_audit.json`). No timing was re-run.", "",
      "## Verdicts", "", "| Claim | Verdict | Finding | Erratum |", "|---|---|---|---|"]
for k, (v, f, e) in verdicts.items():
    md.append(f"| {k} | {v} | {f} | {', '.join(e) or '-'} |")
md += ["", "## Embedded tables", "", "| Table | rows | Inc<COL | Dec<COL | Dec>Inc | Inc>OL | rows with Inc not > OL |", "|---|---|---|---|---|---|---|"]
for name, t in (("data3 (real CFGs)", t3), ("data (random)", t1), ("data2 (locality)", t2)):
    md.append(f"| {name} | {t['rows']} | {t['inc_lt_cumulative_offline']} | {t['dec_lt_cumulative_offline']} | {t['dec_gt_inc']} | {t['inc_gt_single_offline']} | {t['violations_inc_not_gt_single_offline'] or '-'} |")
md += ["", "## Corpus counts", "", "| Directory | .gdl files | func_ files | graphs with >= 1 edge loaded |", "|---|---|---|---|"]
for k, v in cc.items():
    md.append(f"| {k} | {v['gdl_files']} | {v['func_files']} | {v['graphs_loaded_by_get_real_cfgs']} |")
md += ["", "The fraction of graphs loaded is much lower than the file count (single-block functions have no edges); the paper's plots (316 sizes) are per size bucket and are not tied to these counts here.", "",
       "## Errata decisions", "",
       "- **E24** confirmed-computational (n = 2..5 of data3.csv).",
       "- **E25** confirmed-audit: distinctness is enforced by the generator but unstated; the self-loop remark added.",
       "- **E26** new, confirmed-audit: counts include calls.gdl.",
       "- **E27** new, confirmed-audit: the committed harness fails in experiment 2 (artifact note).", ""]
(ROOT / "audit/EMPIRICAL_AUDIT.md").write_text("\n".join(md), encoding="utf-8")

plan = json.loads((ROOT / "ROUND_PLAN.json").read_text(encoding="utf-8"))
for r in plan["rounds"]:
    if r["id"] == "R08":
        r["status"] = "done"
plan["current_round"] = "R09"
(ROOT / "ROUND_PLAN.json").write_text(json.dumps(plan, indent=2, ensure_ascii=False), encoding="utf-8")
print("ok")
