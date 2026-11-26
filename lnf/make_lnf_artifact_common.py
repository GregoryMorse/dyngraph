"""Shared machinery for the two dynamic-LNF review artifacts (reducible and
irreducible manuscripts). Mirrors bfs/make_bfs_artifact.py: explicit manifests
with one purpose per file, a generated README with reproduction commands and
the certifying git commit, loud failure on missing files. The only sanctioned
directory sweep is the redistributable open-source CFG-corpus subset
(smbd, vsftpd), enumerated file by file at package time.
"""
import os, sys, glob, platform, subprocess, zipfile, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))       # .../lnf
ROOT = os.path.dirname(HERE)                            # repo root

# root modules: the full import closure of the lnf package (dfs/dominators/
# sccreach import cfg, which imports bfs and the frozen legacy lnf.py)
ROOT_MODULES = [
    ("LICENSE",       "MIT license covering every file in this artifact"),
    ("graph.py",      "Tree, DisjointSet, digraph utilities, random generators, real-CFG loader"),
    ("dfs.py",        "fully dynamic DFS backend (edge classification, incremental/decremental repair)"),
    ("dominators.py", "dominator algorithms incl. the DJ-graph updates the LNF-driven verifier drives"),
    ("sccreach.py",   "Tarjan SCC (used by the Steensgaard oracle and derivations)"),
    ("cfg.py",        "Digraph convenience wrapper (import dependency of dfs/dominators/sccreach)"),
    ("bfs.py",        "BFS layer (import dependency of cfg.py only; not exercised)"),
    ("lnf.py",        "FROZEN legacy monolith: import dependency of cfg.py, kept for diffing; "
                      "the audited implementation is the lnf/ package"),
]

LNF_CORE = [
    ("lnf/lnf_common.py",  "LNF state: constants, init, node ops"),
    ("lnf/lnf_red.py",     "reducible incremental/decremental maintenance (companion paper's algorithms)"),
    ("lnf/lnf_irred.py",   "Havlak core with re-entry records: inc/dec + reparenting pass"),
    ("lnf/lnf_offline.py", "offline oracles: Tarjan, Havlak, Wei et al., reduced Havlak, SGL, Steensgaard, refined"),
    ("lnf/lnf_verify.py",  "oracle-checked suites, invariants checker, dedicated drivers, dominator verifier"),
    ("lnf/SPECLNF.md",     "design spec, audit, milestones, and complete defect/finding log"),
]

#import dependency of graph_enum.py (root shim over the rfg_enum package);
#the 396MB ffd_asm_tables.json refined-assembly cache is deliberately NOT
#shipped -- every cache load in rfg_enum/core.py is existence-guarded and the
#LNF suites never need it
RFG_ENUM = [
    ("rfg_enum/__init__.py",           "rfg_enum package init (graph_enum.py is a shim over it)"),
    ("rfg_enum/core.py",               "enumeration/counting core: isomorph-free CFG generator, T1/T2 oracle, exact counts"),
    ("rfg_enum/definitions.py",        "family definitions facade"),
    ("rfg_enum/enumeration.py",        "generator facade"),
    ("rfg_enum/all_valid.py",          "all-valid family facade"),
    ("rfg_enum/some_valid.py",         "some-valid family facade"),
    ("rfg_enum/labeled_recurrence.py", "labeled recurrence facade"),
    ("rfg_enum/equivariant_recurrence.py", "equivariant (Burnside) recurrence facade"),
    ("rfg_enum/election_reducibility.py",  "election-reducibility facade"),
    ("rfg_enum/reducibility_oracles.py",   "reducibility oracle facade"),
    ("rfg_enum/oeis.py",               "OEIS sequence program facade"),
    ("rfg_enum/verification.py",       "counting verification facade"),
    ("rfg_enum/s_core_degree_tables.json", "small disk cache: degree-refined s-core tables"),
    ("rfg_enum/ff_asm_tables.json",    "small disk cache: level-assembly tables"),
    ("rfg_enum/README.md",             "package overview"),
    ("rfg_enum/PROVENANCE.md",         "how every table/count was produced and checked"),
]

CORPUS_LIBS = ["smbd", "vsftpd"]  # open-source, redistributable; Windows-binary
                                  # CFGs ship only as *_sanitized in the repository

README_TEMPLATE = """# {title} -- review artifact

The implementation, experiment drivers, validation evidence, and data needed
to rerun the results of *{paper_title}*. Manuscripts and bibliographies are
distributed separately and are deliberately excluded. {scope_note}File
inventory at the bottom.

## Environment, license, and source repository

Produced with CPython {python} on {platform}.
Pure standard library -- no third-party dependencies (matplotlib is imported
only by timing helpers this artifact never calls).
License: MIT (see `LICENSE`, covering every file in this artifact).
Source repository: https://github.com/GregoryMorse/dyngraph -- the
authoritative home of the implementation, the audit drivers, and the FULL
real-CFG corpus.

## Layout

The audited implementation is the `lnf/` package; `lnf.py` at the root is the
FROZEN pre-audit legacy monolith, included only because `cfg.py` imports it
(and for diffing against the audited package). The
`lnf/audit/` scripts are the experiment drivers. `cfgs/` contains the
redistributable open-source subset of the real-CFG corpus (smbd, vsftpd);
the full corpus (including sanitized Windows-binary CFGs: kernel32.dll,
user32.dll, explorer.exe, and sendmail) is tracked in `cfgs/` of the source
repository above -- point `CFG_DIR` at a checkout to reproduce the exact
paper buckets, which sample across all six binaries.

## Reproduce every number in the paper (one command)

    python {runner}

Add `--big` for the largest benchmark sizes quoted in the paper (slower).
Suite drivers use fixed seeds and print exact operation counts; the expected
totals are stated in the manuscript's experimental section and should be
reproduced digit-for-digit (timings vary with hardware; counts do not).
{extra_commands}
## Version

{commit}

## Files

{inventory}
"""


def git_commit(paths=None):
    #certify the packaged files: -uno restricts to TRACKED modifications, and
    #`paths` (when given) restricts further to the files this artifact ships,
    #so unrelated work elsewhere in the repository -- including a transcript
    #of the OTHER artifact being regenerated -- does not spoil the certificate
    try:
        h = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,
                           capture_output=True, text=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain", "-uno"], cwd=ROOT,
                               capture_output=True, text=True).stdout
        if not h:
            return "not a git checkout"
        dirty_files = {ln[3:].split(" -> ")[-1].strip().strip('"')
                       for ln in dirty.splitlines() if ln.strip()}
        if paths is not None:
            dirty_files &= {p.replace(os.sep, "/") for p in paths}
        if dirty_files:
            return (f"git commit {h} -- WARNING: packaged tracked files have "
                    f"uncommitted changes ({', '.join(sorted(dirty_files))}); "
                    f"commit and re-run this script so the hash certifies "
                    f"these exact files")
        return (f"git commit {h} (every packaged tracked file is clean at "
                f"this commit; per-file SHA-256 in MANIFEST.sha256)")
    except OSError:
        return "git unavailable"


def corpus_manifest():
    out = []
    for lib in CORPUS_LIBS:
        files = sorted(glob.glob(os.path.join(ROOT, "cfgs", lib, "*.gdl")))
        if not files:
            sys.exit(f"MISSING corpus subset: cfgs/{lib}")
        for f in files:
            rel = os.path.relpath(f, ROOT).replace(os.sep, "/")
            out.append((rel, None))
    return out


def build(zip_name, readme_name, manifest, title, paper_title, runner,
          texbase, extra_commands="", scope_note=""):
    corpus = corpus_manifest()
    #manifest entries are (repo_path, purpose) or (repo_path, purpose,
    #arcname) -- the third element renames the file inside the zip
    manifest = [(e[0], e[1], e[2] if len(e) > 2 else e[0]) for e in manifest]
    # A future manifest edit must not silently reintroduce a private paper.
    for source, _, archive_name in manifest:
        for name in (source, archive_name):
            parts = name.replace("\\", "/").split("/")
            if (any(part in {"bfs_paper", "lnf_paper", "enum_paper", ".lake", ".git", "__pycache__"}
                    for part in parts)
                    or os.path.splitext(name)[1].lower() in {".tex", ".bib", ".pdf", ".docx", ".zip", ".pyc"}):
                raise ValueError("Private manuscript/cache/archive in code manifest: " + name)
    packaged_paths = [e[0] for e in manifest] + [p for p, _ in corpus]
    inv = "\n".join(
        f"- `{arc}` -- {why}"
        + (f" (repository path `{src}`)" if arc != src else "")
        for src, why, arc in manifest)
    inv += (f"\n- `cfgs/{{{','.join(CORPUS_LIBS)}}}/*.gdl` -- open-source "
            f"real-CFG corpus subset ({len(corpus)} files)")
    readme = README_TEMPLATE.format(
        title=title, paper_title=paper_title, python=sys.version.split()[0],
        platform=platform.platform(), runner=runner, texbase=texbase,
        extra_commands=extra_commands, scope_note=scope_note,
        commit=git_commit(packaged_paths), inventory=inv)
    readme_path = os.path.join(HERE, readme_name)
    with open(readme_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(readme)

    manifest = manifest + [("lnf/" + readme_name,
                            "generated file inventory + commands",
                            "lnf/" + readme_name)]
    missing = [src for src, _, _ in manifest
               if not os.path.isfile(os.path.join(ROOT, src))]
    if missing:
        sys.exit("MISSING (refusing to package): " + ", ".join(missing))

    outdir = os.path.join(ROOT, "artifacts")
    os.makedirs(outdir, exist_ok=True)
    out = os.path.join(outdir, zip_name)
    sha_lines = []
    temporary = out + ".tmp"
    with zipfile.ZipFile(temporary, "w", zipfile.ZIP_DEFLATED) as z:
        for src, _, arc in manifest + [(p, w, p) for p, w in corpus]:
            full = os.path.join(ROOT, src)
            z.write(full, arcname=arc)
            with open(full, "rb") as f:
                sha_lines.append(hashlib.sha256(f.read()).hexdigest() + "  " + arc)
        z.writestr("MANIFEST.sha256", "\n".join(sha_lines) + "\n")
    os.replace(temporary, out)
    total = os.path.getsize(out)
    print(f"Wrote {out} ({total/1e6:.2f} MB, "
          f"{len(manifest)} listed files + {len(corpus)} corpus files)")
    for src, _, _ in manifest:
        print(f"  {os.path.getsize(os.path.join(ROOT, src)):>9,}  {src}")
    print("\n" + git_commit(packaged_paths))
