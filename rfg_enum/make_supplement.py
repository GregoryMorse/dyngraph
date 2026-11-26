"""Build the code-artifact ZIPs for the enumeration paper.

Bundles rfg_enum/ (sources, shipped table caches, probes, tooling,
README, the current Lean formalization and verification evidence), the
pre-generated OEIS b-files, and a SHA-256 manifest. Manuscripts and compiled
proof caches are never included. Run from the repo root:

    python rfg_enum/make_supplement.py            # full bundle
    python rfg_enum/make_supplement.py --no-big   # slim: skip the
                                                  # refined-table cache
                                                  # (recomputable)
    python rfg_enum/make_supplement.py --both     # regenerate both variants
    python -m rfg_enum.refresh_artifact_manifest  # verify and index both ZIPs

Output: artifacts/rfge_supplement_full.zip, or
        artifacts/rfge_supplement_slim.zip with --no-big.
Both archives are tracked; manuscripts are distributed separately.
"""
import hashlib
import json
import os
import sys
import zipfile
from pathlib import Path, PurePosixPath

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

RFG_SMALL = [
    ".gitattributes", "README.md", "PROVENANCE.md", "ff_asm_kernel.c", "ff_asm_tables.json",
    "s_core_degree_tables.json", "sequence_data.json",
    "ffd_asm_message_tables.sqlite3",
    "OEIS_SUBMISSION_LEDGER.txt", "oeis_proof_ledger.json",
    "PAPER_FORMAL_MAP.json",
]
RFG_BIG = ["ffd_asm_tables.json", "ffd_asm_tables.sqlite3"]
RESULTS = ["focus_tree_benchmarks.json",
           "colored_n11_partial_20260922.txt",
           "colored_n12_partial_20260922.txt",
           "colored_n12_complete_20260923.txt",
           "t2_public_prefix16_20260929.json",
           "r2_public_prefix16_20260929.json"]


def is_private_submission_path(name):
  """Reject retired submission material, not formal proof evidence."""
  parts = PurePosixPath(name).parts
  if {"enum_paper", "oeis_profile", "oeis_uploads"}.intersection(parts):
    return True
  if len(parts) == 2 and parts[0] == "rfg_enum":
    return parts[1].startswith("REFEREE_") or parts[1] in {
      "A398335_EDITOR_REPLY.txt", "a398335.py", "OEIS_A401321_DEPENDENCIES.txt",
      "OEIS_EDITOR_PRIORITY_20261007.txt", "build_oeis_uploads.py",
      "bfile_remote_completion.py", "bfile_remote_completion_plan.json",
    }
  if len(parts) == 3 and parts[:2] == ("rfg_enum", "probes"):
    return parts[2] in {
      "review_next_three_drafts.py", "summarize_oeis_submission_validation.py",
      "verify_a398335_standalone.py", "verify_final_six_submissions.py",
      "verify_oeis_dependency_uploads.py", "verify_unlabeled_dependency_uploads.py",
      "verify_valid_header_drafts.py", "verify_valid_header_submission_readiness.py",
    }
  return False


def public_formal_files():
  """Select source/evidence files without traversing build or private trees."""
  formal = Path(ROOT) / "rfg_enum/formal"
  if not (formal / "RELOCATION.json").is_file():
    raise ValueError("Current rfg_enum/formal relocation evidence is required")
  excluded = {".git", ".lake", "__pycache__", "build-reports", "paper", "artifacts"}
  build_suffixes = {".olean", ".ilean", ".ir", ".o", ".a", ".so", ".dll", ".trace", ".pyc"}
  for folder, dirs, names in os.walk(formal):
    dirs[:] = sorted(d for d in dirs if d not in excluded)
    for name in sorted(names):
      path = Path(folder) / name
      if path.suffix in build_suffixes or name.endswith(".tmp"):
        continue
      if path.suffix.lower() in {".tex", ".bib", ".bbl", ".pdf", ".doc", ".docx", ".odt"}:
        raise ValueError("Private manuscript in formal payload: " + str(path))
      if path.is_symlink():
        raise ValueError("Symlinks are not permitted in the formal payload")
      yield path.relative_to(ROOT).as_posix(), str(path)


def gather(no_big):
  files = [("LICENSE", os.path.join(ROOT, "LICENSE"))]
  rfg = os.path.join(ROOT, "rfg_enum")
  for f in sorted(os.listdir(rfg)):
    if f.endswith(".py"):
      files.append(("rfg_enum/" + f, os.path.join(rfg, f)))
  for f in RFG_SMALL + ([] if no_big else RFG_BIG):
    files.append(("rfg_enum/" + f, os.path.join(rfg, f)))
  probes = os.path.join(rfg, "probes")
  for f in sorted(os.listdir(probes)):
    if f.endswith((".py", ".md", ".c", ".sh")) or f in ("dist10.json",
                                                 "vhd10_server_R.json",
                                                 "vhd11_partial.json",
                                                 "vhd11_complete.json"):
      files.append(("rfg_enum/probes/" + f, os.path.join(probes, f)))
  files.extend(public_formal_files())
  for f in RESULTS:
    files.append(("results/" + f, os.path.join(ROOT, "results", f)))
  # Diagnostic logs and temporary campaign outputs stay local.  Only the
  # explicit mathematical result records above enter a frozen supplement.
  bfiles = os.path.join(rfg, "bfiles")
  with open(os.path.join(rfg, "sequence_data.json"), encoding="utf-8") as fp:
    families = json.load(fp)["families"]
  assigned = {key: meta["oeis_id"][1:]
              for key, meta in families.items() if meta.get("oeis_id")}
  required = {"b%s.txt" % digits for digits in assigned.values()}
  present = set(os.listdir(bfiles))
  absent = sorted(required - present)
  if absent:
    sys.exit("assigned OEIS b-files missing: " + ", ".join(absent) +
             " -- run rfg_enum.core.write_oeis_bfiles() before packaging")
  legacy_assigned = {"b_%s.txt" % key for key in assigned}
  for f in sorted(os.listdir(bfiles)):
    if f.endswith(".txt") and f not in legacy_assigned:
      files.append(("rfg_enum/bfiles/" + f, os.path.join(bfiles, f)))
  missing = [a for a, p in files if not os.path.exists(p)]
  if missing:
    sys.exit("missing supplement files: " + ", ".join(missing))
  private = [name for name, _ in files if is_private_submission_path(name)]
  if private:
    sys.exit("private submission files in supplement: " + ", ".join(private))
  return files


def build(no_big):
  outdir = os.path.join(ROOT, "artifacts")
  os.makedirs(outdir, exist_ok=True)
  OUT = os.path.join(outdir, "rfge_supplement_slim.zip" if no_big
                     else "rfge_supplement_full.zip")
  files = gather(no_big)
  manifest = []
  temporary = OUT + ".tmp"
  with zipfile.ZipFile(temporary, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for arc, path in files:
      z.write(path, "rfge_supplement/" + arc)
      digest = hashlib.sha256()
      with open(path, "rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
          digest.update(block)
      h = digest.hexdigest()
      manifest.append(f"{h}  {arc}")
    z.writestr("rfge_supplement/MANIFEST.sha256", "\n".join(manifest) + "\n")
  os.replace(temporary, OUT)
  size = os.path.getsize(OUT)
  print(f"wrote {OUT}: {len(files)} files + manifest, "
        f"{size/1e6:.1f} MB{' (--no-big)' if no_big else ''}")


def main():
  for no_big in ([True,False] if '--both' in sys.argv else ['--no-big' in sys.argv]):
    build(no_big)


if __name__ == "__main__":
  main()
