"""Build deterministic, proof-only Palomar comparison packages from a Git commit."""
import argparse
import json
import re
import subprocess
from hashlib import sha256
from pathlib import Path, PurePosixPath
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

TOOLCHAIN = b"leanprover/lean4:v4.35.0-rc3\n"
RECEIPTS = {
    "ordinary": {
        "mathematical": "bfs/formal/ordinary/evidence/r05-paper-cuts/receipt.json",
        "mathematical_hash": "1d6cb200568423dc8bc4beb9194ee50270e642c1426859fce470e68f472edc01",
        "closure_size": 503,
        "comparisons": (
            ("type-comparison-169.json", "60e9a841d81a9dd1b3aa003e2fdaa2c33aea387e1e3976b35b6faadcbd69c169"),
            ("type-comparison-166.json", "8f75793e25e42aa05d11d7823696205629f41fb3abb43b43cb834052a1267ce6"),
        ),
        "subject": (
            "The initialized history, queries, work counts, space observations and sparse lower bounds"
        ),
    },
    "lexbfs": {
        "mathematical": "bfs/formal/paper/evidence/fresh_replay_166/receipt.json",
        "mathematical_hash": "b1d5bc0c95b01b1448c94cd6a3faee5a5bf9a224d9d7d8f3436b60c2aab2d35c",
        "closure_size": 1007,
        "comparisons": (
            ("type-comparison-167.json", "314c902bbc6a5e0b690d9af59b0908cde799eb5e048aee9750e96c8b8749cf5c"),
        ),
        "subject": "Initialized correctness, expected work, simultaneous space, replay and instability",
    },
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
ROOT = Path(__file__).resolve().parents[3]


def digest(data):
    return sha256(data).hexdigest()


def git(*args, **kwargs):
    return subprocess.check_output(["git", *args], cwd=ROOT, **kwargs)


def blobs(revision, paths):
    request = "".join(f"{revision}:{p}\n" for p in paths).encode()
    response = git("cat-file", "--batch", input=request)
    start = 0
    result = {}
    for path in paths:
        end = response.index(b"\n", start)
        header = response[start:end].split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"Expected a committed regular blob at {path}")
        count = int(header[2])
        start, end = end + 1, end + 1 + count
        result[path] = response[start:end]
        if response[end:end + 1] != b"\n":
            raise ValueError(f"Invalid Git object framing at {path}")
        start = end + 1
    if start != len(response):
        raise ValueError("Trailing Git object data")
    return result


def assemble(paper, revision):
    pins = RECEIPTS[paper]
    receipt = git("show", f"{revision}:{pins['mathematical']}")
    if digest(receipt) != pins["mathematical_hash"]:
        raise ValueError(f"Unexpected mathematical receipt hash for {paper}")
    accepted = json.loads(receipt)
    sources = accepted["sources"]
    if len(sources) != pins["closure_size"] or not accepted["fresh_imported_kernel"]:
        raise ValueError(f"Invalid mathematical receipt for {paper}")
    module_files = {}
    for name, item in sources.items():
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
            raise ValueError(f"Invalid proof module name {name}")
        module_files[name] = (
            f"bfs/formal/paper/{item['path']}" if paper == "lexbfs" else item["path"]
        )
    folder = f"bfs/formal/palomar/{paper}/"
    for comparison_file, comparison_hash in pins["comparisons"]:
        if git("ls-tree", "--name-only", revision, "--", folder + comparison_file):
            break
    else:
        raise ValueError(f"Committed comparison receipt missing for {paper}")
    comparison_data = git("show", f"{revision}:{folder}{comparison_file}")
    if digest(comparison_data) != comparison_hash:
        raise ValueError(f"Unexpected independent comparison receipt hash for {paper}")
    comparison = json.loads(comparison_data)
    leaves = comparison["sources"] if paper == "lexbfs" else comparison["source_sha256"]
    portable = [*leaves, "comparator.json", comparison_file]
    needed = ["LICENSE", *module_files.values(), *(folder + name for name in portable)]
    data = blobs(revision, needed)

    for name, path in module_files.items():
        if digest(data[path]) != sources[name]["sha256"]:
            raise ValueError(f"Mathematical source hash differs at {name}")
    for name, expected in leaves.items():
        if digest(data[folder + name]) != expected:
            raise ValueError(f"Independent comparison source hash differs at {name}")
    files = {
        **{f"proof/{name}.lean": data[path] for name, path in module_files.items()},
        **{name: data[folder + name] for name in portable},
        "LICENSE": data["LICENSE"],
        "lean-toolchain": TOOLCHAIN,
        "mathematical-receipt.json": receipt,
    }
    config = json.loads(files["comparator.json"])
    compared_config = comparison.get("comparison_inputs_sha256", {}).get("comparator.json")
    if compared_config is not None and digest(files["comparator.json"]) != compared_config:
        raise ValueError(f"Comparator configuration differs from the comparison receipt for {paper}")
    if set(config["permitted_axioms"]) != STANDARD or not config["theorem_names"]:
        raise ValueError("Unexpected Comparator policy")
    if re.search(rb"^(?:public |meta )*import[ \t]+", files["Challenge.lean"], re.M):
        raise ValueError("The independent Challenge should use only Lean core")
    main = f"{paper}PalomarProof"
    libraries = ["Challenge", "Solution"]
    if paper == "lexbfs":
        libraries.append("PalomarSeededSpace")
    libraries.extend(n.removesuffix(".lean") for n in leaves if n.endswith("Audit.lean"))
    build_options = folder + "build-options.json"
    mode = git("ls-tree", "--format=%(objectmode)", revision, "--", build_options).strip()
    lean_memory = 3500
    if mode:
        if mode != b"100644":
            raise ValueError(f"Invalid build options mode at {build_options}")
        files["build-options.json"] = git("show", f"{revision}:{build_options}")
        lean_memory = json.loads(files["build-options.json"])["lean_memory_mib"]
        if type(lean_memory) is not int or not 1 <= lean_memory <= 7168:
            raise ValueError(f"Invalid per-process Lean limit at {build_options}")
    lean_args = f'weakLeanArgs = ["-j1", "--memory={lean_memory}"]\n\n'
    lake = f'name = "{main}"\ndefaultTargets = ["Solution"]\n\n'
    lake += '[[lean_lib]]\nname = "ProofDevelopment"\nsrcDir = "proof"\nroots = [\n'
    lake += "".join(f'  "{name}",\n' for name in sorted(module_files)) + "]\n"
    lake += lean_args
    for n in libraries:
        lake += f'[[lean_lib]]\nname = "{n}"\n' + lean_args
    files["lakefile.toml"] = lake.encode()
    lake_manifest = {
        "version": "1.3.0",
        "packagesDir": ".lake/packages",
        "packages": [],
        "name": main,
        "lakeDir": ".lake",
        "fixedToolchain": False,
    }
    files["lake-manifest.json"] = (json.dumps(lake_manifest, indent=2) + "\n").encode()
    readme = folder + "README.md"
    readme_mode = git("ls-tree", "--format=%(objectmode)", revision, "--", readme).strip()
    if readme_mode and readme_mode != b"100644":
        raise ValueError(f"Invalid statement guide mode at {readme}")
    fallback = (
        f"# {paper} BFS mathematical comparison snapshot\n\n"
        f"{pins['subject']} are stated in `Challenge.lean` and connected to the actual Lean model in `Solution.lean`. "
        "The three standard axioms are permitted. The attached receipts identify the kernel-checked mathematics "
        "and the independently compiled statement types.\n\n"
        "This is a source-only comparison snapshot. Final Palomar metadata requires the precise corrected public "
        "manuscript and artifact references.\n\n"
    ).encode()
    guide = git("show", f"{revision}:{readme}").rstrip() + b"\n\n" if readme_mode else fallback
    files["README.md"] = guide + f"Source commit `{revision}`.\n".encode()
    source_manifest = {
        "revision": revision,
        "paper": paper,
        "files": {path: digest(raw) for path, raw in files.items()},
    }
    files["source-manifest.json"] = (json.dumps(source_manifest, indent=2) + "\n").encode()
    for name, data in files.items():
        p = PurePosixPath(name)
        if p.is_absolute() or ".." in p.parts or p.suffix not in {
            "", ".json", ".lean", ".md", ".toml"
        }:
            raise ValueError(f"Invalid source archive path {name}")
        if p.suffix == ".lean":
            lines = data.splitlines()
            if not lines or lines[0] != b"module" or len(lines) > 10000:
                raise ValueError(f"Invalid Lean file {name}")
            if name == "Challenge.lean" and (len(lines) > 1000 or len(data) > 100 * 1024):
                raise ValueError("Challenge exceeds the Palomar limit")
    if sum(map(len, files.values())) >= 500 * 1024 * 1024:
        raise ValueError("Source archive exceeds the Palomar checkout limit")
    return files

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--revision", default="HEAD")
    args = parser.parse_args()
    revision = git(
        "rev-parse", "--verify", "--end-of-options", args.revision + "^{commit}", text=True
    ).strip()
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("Expected an exact Git SHA-1")
    args.output.mkdir(parents=True, exist_ok=True)
    for paper in RECEIPTS:
        files = assemble(paper, revision)
        output = args.output / f"{paper}-palomar-{revision[:10]}.zip"
        with ZipFile(output, "x", ZIP_DEFLATED, compresslevel=6) as package:
            for filename, raw in sorted(files.items()):
                package.writestr(ZipInfo(filename), raw, compress_type=ZIP_DEFLATED, compresslevel=6)
        with ZipFile(output) as package:
            if package.testzip() is not None or any(
                package.read(name) != data for name, data in files.items()
            ):
                raise ValueError(f"Source package did not round trip: {output.name}")
        print(output, len(files), "members", digest(output.read_bytes()))

if __name__ == "__main__":
    main()
