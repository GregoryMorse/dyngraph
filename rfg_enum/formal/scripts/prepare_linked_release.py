"""Prepare the three linked registry profiles without changing any Lean proof.

Principal packages and author-approved supporting material have different
roles. All 74 original rows remain in the crosswalk. This command is a local
packaging operation, not a fresh Lake build, CI pass or submission.
"""
from collections import defaultdict
from pathlib import Path
import argparse
import hashlib
import json
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
GS = ROOT / "development/grouped_statement"
sys.path.insert(0, str(GS))
S = "ReducibleFlow.Statement."


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((json.dumps(value, indent=2) + "\n").encode())


def row_mapping():
    """Explicit mathematical routing, not a blanket 74-row green flag."""
    result = {}

    def principal(ids, subject, root, fields):
        for identifier in ids.split():
            assert identifier not in result
            result[identifier] = dict(role="principal", entry=subject,
                compared_declarations=[S + root], specification_fields=fields)

    def supporting(ids, group, authorization):
        for identifier in ids.split():
            assert identifier not in result
            result[identifier] = dict(role="verified_support", supporting_group=group,
                scope_authorization=authorization,
                reconstruction="final_publication_scope_from_interfaces")

    principal("prop:loops prop:entry prop:bij", "rooted", "rooted_enumeration_package",
              ["RootedEnumerationSpecification.identities"])
    principal("thm:W prop:Btable prop:Dtable prop:Atable prop:Wtable thm:labeledsys "
              "prop:G2table prop:G3table", "rooted", "rooted_enumeration_package",
              ["RootedEnumerationSpecification.labeled"])
    principal("prop:eqsystem thm:eqburnside", "rooted", "rooted_enumeration_package",
              ["RootedEnumerationSpecification.equivariant"])
    principal("lem:unpointed-t2", "rooted", "rooted_normal_form_package",
              ["RootedNormalFormSpecification.normalForm"])
    supporting("lem:cychead lem:subhead lem:uentry thm:hier thm:decomp lem:detour "
               "lem:quot lem:unquot cor:edgedel cor:edgeadd thm:peel lem:gap",
               "StructuralSupportingSpecification.rootedStructure",
               "Author approved generic rooted closure/gluing as fully verified support.")
    supporting("lem:orbit", "StructuralSupportingSpecification.decoratedOrbitTransfer",
               "Author approved the decorated-region transfer lemma as verified support.")
    for identifiers, field in [
        ("cert:sem cor:reversal", "singleEntryAndReversal"),
        ("cert:ret lem:flatsem lem:uret cert:sese lem:sinkdel lem:retattach", "everyRootGeometry"),
        ("thm:flatgrammar prop:flatclosed prop:phiclosed thm:vall", "ordinarySpecies"),
        ("prop:vall-cycle-index", "rootedCycleIndex"),
        ("lem:vall-block-local lem:vall-sp", "support"),
        ("thm:vall-unlabelled-closed prop:vall-eleven prop:vall-derangement-full",
         "closedUnpointedCycleIndex"),
        ("thm:edgebound", "edgeBoundAndWitnesses"),
        ("prop:uee-unlabeled", "uniqueEntrySpecies"),
    ]:
        principal(identifiers, "structure", "publication_structure_package",
                  ["PublicationStructureSpecification." + field])
    principal("prop:fsclosed", "structure", "flat_strong_family_package",
              ["FlatStrongNumberOutput"])
    for identifiers, fields in [
        ("prop:election", ["claim_someComponents", "claim_everyComponents"]),
        ("thm:twocolor", ["claim_labeledElections"]),
        ("prop:election-eq cor:t2-some-burnside", ["claim_gamma_recurrence",
            "claim_gamma_decreases", "claim_determinant", "claim_producers_gamma",
            "claim_producers_primitive", "claim_producers_fixed", "claim_producers_classes"]),
        ("prop:moments cert:sinkhop", ["claim_moments_binomial", "claim_moments_inversion",
            "claim_moments_noSingleHeader", "claim_moments_somewhereCount"]),
        ("thm:t2-mass", ["claim_massRecurrence_recurrence", "claim_massRecurrence_decreases",
            "claim_massRecurrence_singleton", "claim_massRecurrence_unit", "claim_massUnit"]),
        ("lem:two-terminal thm:t2-two", ["claim_terminalStructure_structureTheorem",
            "claim_terminalStructure_count", "claim_terminalFans_recurrence",
            "claim_terminalFans_total", "claim_twoAllLabels", "claim_twoSecondMoment",
            "claim_twoRootRecurrence_recurrence"]),
    ]:
        # The complete uniquely specified record is a compared value. Its
        # type contains all 91 equations and 40 assertions, not a count oracle.
        principal(identifiers, "arithmetic", "publicationArithmetic",
                  ["PublicationArithmetic." + field for field in fields])
    supporting("lem:lift prop:fmmdag cert:fmm cor:bretbase cert:levelconj cert:core "
               "thm:towers prop:focusstruct cert:focus prop:closedtables prop:domred "
               "lem:layers prop:ffdp lem:focusorbitcompress lem:reflift lem:layersieve "
               "prop:ffdpcorrect", "LegacyDPStatisticsSpecification",
               "Author approved older tower/layer/degree-DP algorithms as verified support; "
               "all counting families remain principal, including explicit self-core and flat-strong ports.")
    return result


def source_layout():
    """Resolve the actual import closure into per-directory Lake libraries."""
    files = list(ROOT.glob("*.lean")) + list(GS.rglob("*.lean"))
    by_name = defaultdict(list)
    for path in files:
        by_name[path.stem].append(path)
    selected, visiting, external = {}, set(), set()

    def visit(name):
        assert name not in visiting, ("import cycle", name)
        if name in selected:
            return
        assert len(by_name[name]) == 1, ("ambiguous/missing module", name, by_name[name])
        visiting.add(name)
        path = by_name[name][0]
        text = path.read_text(encoding="utf-8")
        assert text.startswith("module\n") and len(text.splitlines()) <= 10000, name
        selected[name] = path
        for dependency in re.findall(r"(?m)^(?:public )?(?:meta )?import (?:all )?(\S+)", text):
            if dependency in by_name:
                visit(dependency)
            else:
                assert dependency.split(".")[0] in {"Init", "Std", "Lean", "Lake", "Mathlib"}, dependency
                external.add(dependency)
        visiting.remove(name)

    for root in ("FinalPublicationScope", "InspectFinalPublicationScope",
                 "RebalancedRootedChallenge", "RebalancedStructureChallenge",
                 "PublicationArithmeticChallenge"):
        visit(root)
    groups = defaultdict(list)
    for name, path in selected.items():
        if path.parent != ROOT:
            groups[path.parent.relative_to(ROOT).as_posix()].append(name)
    return selected, groups, sorted(external)


def metadata_bytes(subject):
    titles = {
        "rooted": "Rooted Reducible Flow Graph Enumeration",
        "structure": "Every-Root Reducibility and Graph Counting Species",
        "arithmetic": "Inverse-Contraction Recurrences and Root Elections",
    }
    template = (ROOT/'formalization.yaml').read_text(encoding='utf-8')
    return template.replace('name: Exact Enumeration of Reducible Flow Graphs and Root Elections',
                            'name: ' + titles[subject], 1).encode()


def profiles():
    subjects = {}
    for subject, folder in [("rooted", "rebalanced_companions"),
                            ("structure", "rebalanced_companions"),
                            ("arithmetic", "arithmetic_theory")]:
        config_path = GS / "rebalanced_verification" / ("rebalanced-" + subject + "-comparator.json")
        config = read(config_path)
        challenge = GS / folder / (config["challenge_module"] + ".lean")
        solution = GS / folder / (config["solution_module"] + ".lean")
        subjects[subject] = dict(
            challenge=challenge.relative_to(ROOT).as_posix(),
            solution=solution.relative_to(ROOT).as_posix(),
            comparator=config_path.relative_to(ROOT).as_posix(),
            metadata="palomar/" + subject + "-formalization.yaml",
            metadata_sha256=hashlib.sha256(metadata_bytes(subject)).hexdigest(),
            challenge_sha256=sha(challenge), solution_sha256=sha(solution),
            comparator_sha256=sha(config_path),
            lines=len(challenge.read_bytes().splitlines()), bytes=challenge.stat().st_size,
            compared_theorems=len(config["theorem_names"]), specified_values=len(config["definition_names"]))
    return subjects


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="Write generated manifests and Lake library layout.")
    args = parser.parse_args()
    from validate_rebalanced_official import validate
    official = validate()  # Exact current reports, native proofs, DAG and all tampering controls.
    assert official["all_three_official_interfaces_pass"]
    inventory = read(ROOT / "evidence/STATEMENT_INVENTORY.json")
    proof_map = read(ROOT / "evidence/proof_map.json")
    mapping = row_mapping()
    assert set(mapping) == {row["id"] for row in inventory} == set(proof_map)
    rows = []
    for original in inventory:
        identifier = original["id"]
        assert original["status"] == proof_map[identifier]["status"] == "closed"
        row = dict(id=identifier, title=original["title"], original_statement_sha256=original["statement_sha256"],
                   baseline_lean_obligation="closed", preserved_proof_roots=proof_map[identifier]["lean_theorems"],
                   **mapping[identifier])
        assert row["preserved_proof_roots"]
        if row["role"] == "principal":
            config = read(GS / "rebalanced_verification" / ("rebalanced-" + row["entry"] + "-comparator.json"))
            selected = set(config["theorem_names"]) | set(config["definition_names"])
            assert set(row["compared_declarations"]) <= selected, identifier
        rows.append(row)
    scope = GS / "FinalPublicationScope.lean"
    scope_audit = GS / "rebalanced_companions/evidence/FINAL_PUBLICATION_SCOPE.json"
    audit = read(scope_audit)
    assert audit["permitted_axioms_only"]
    assert {S + "final_publication_scope", S + "final_publication_scope_from_interfaces"} <= {
        row["name"] for row in audit["root_axioms"]}
    coverage = dict(schema_version=2, whole_paper_interface_complete=True,
        scope="Three linked entries, one paper; principal claims and author-approved verified support are separate roles.",
        semantic_review="Agent-reviewed crosswalk; not independent human endorsement or a new proof.",
        original_obligations=74, principal_rows=sum(r["role"] == "principal" for r in rows),
        supporting_rows=sum(r["role"] == "verified_support" for r in rows),
        extra_principal_family="selfcore_family_package; all-size graph count and public-program output remain principal",
        final_scope_source_sha256=sha(scope), final_scope_audit_sha256=sha(scope_audit),
        baseline_inventory_sha256=sha(ROOT / "evidence/STATEMENT_INVENTORY.json"),
        preserved_proof_map_sha256=sha(ROOT / "evidence/proof_map.json"),
        official_validation="development/grouped_statement/REBALANCED_OFFICIAL_VALIDATION.json",
        entries=profiles(), rows=rows, public_CI_pass=False, submission_performed=False)
    selected, groups, external = source_layout()
    current = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    marker = "# BEGIN GENERATED ENUM LINKED RELEASE LIBRARIES\n"
    original = current.split(marker)[0].rstrip() + "\n"
    parsed = tomllib.loads(original)
    # Preserve all original proof roots. Only the default release target changes.
    original = re.sub(r'(?m)^defaultTargets = .*$',
                      'defaultTargets = ["EnumLinkedGrouped"]', original)
    def readable_roots(match):
        values = json.loads(match.group(1))
        return 'roots = [\n' + ''.join('  ' + json.dumps(value) + ',\n' for value in values) + ']'
    original = re.sub(r'(?m)^roots = (\[.*\])$', readable_roots, original)
    additions = [marker.rstrip(), '[[require]]', 'name = "mathlib"',
        'git = "https://github.com/leanprover-community/mathlib4.git"',
        'rev = "c55e6e786f49471c72fbddbec5415808896aec1e"', ""]
    for index, (folder, modules) in enumerate(sorted(groups.items())):
        name = "EnumLinkedGrouped" if folder == "development/grouped_statement" else "EnumLinkedPart" + str(index)
        additions += ["[[lean_lib]]", "name = " + json.dumps(name), "srcDir = " + json.dumps(folder),
                      'roots = ['] + ['  ' + json.dumps(module) + ',' for module in sorted(modules)] + [']', '']
    lake = original + "\n" + "\n".join(additions)
    assert max(map(len, lake.splitlines())) < 200
    after = tomllib.loads(lake)
    assert after["lean_lib"][:len(parsed["lean_lib"])] == parsed["lean_lib"]
    manifest = dict(schema_version=1, entries=coverage["entries"],
        source_closure={name: dict(path=path.relative_to(ROOT).as_posix(), sha256=sha(path))
                        for name, path in sorted(selected.items())},
        external_imports=external, mathlib_commit="c55e6e786f49471c72fbddbec5415808896aec1e",
        dependency_lock_sha256=sha(ROOT/'lake-manifest.json'),
        lakefile_sha256=hashlib.sha256(lake.encode()).hexdigest(),
        original_lean_libraries_preserved=True, clean_Lake_build_pass=False,
        clean_public_CI_pass=False, submission_performed=False,
        scope_note="Profiles and import closure are prepared; a fresh pinned Lake build and public CI remain required.")
    if args.apply:
        write(ROOT / "INTERFACE_COVERAGE.json", coverage)
        write(ROOT / "palomar/LINKED_RELEASE.json", manifest)
        (ROOT / "lakefile.toml").write_bytes(lake.encode())
        for subject in coverage['entries']:
            (ROOT / coverage['entries'][subject]['metadata']).write_bytes(metadata_bytes(subject))
        claims = read(ROOT / "PRINCIPAL_CLAIMS.json")
        claims['current_compact_interfaces'].update(
            rooted_lines=999, structural_lines=980, arithmetic_lines=1000,
            exact_type_counts=dict(rooted=179, structural=202, arithmetic=146),
            flat_strong_principal_Challenge_wiring='complete; ordinary fully proved Solution, Challenge-only placeholders',
            all_principal_family_crosswalk_complete=True,
            release_profiles='palomar/LINKED_RELEASE.json',
            release_root_migrated=True, clean_Lake_build_pass=False)
        claims['all_principal_interfaces_complete'] = True
        for family in claims['families']:
            matching = [row for row in rows if row['id'] in family['original_statement_ids']]
            family['current_linked_release'] = dict(
                original_rows=[row['id'] for row in matching],
                principal_rows=[row['id'] for row in matching if row['role'] == 'principal'],
                approved_supporting_rows=[row['id'] for row in matching if row['role'] == 'verified_support'],
                coverage='INTERFACE_COVERAGE.json',
                historical_status_fields_above_not_current_release_scope=True)
        write(ROOT / "PRINCIPAL_CLAIMS.json", claims)
    print(json.dumps(dict(prepared=args.apply, rows=len(rows), principal=coverage["principal_rows"],
        supporting=coverage["supporting_rows"], entries=coverage["entries"],
        source_closure_modules=len(selected), added_lake_libraries=len(groups),
        clean_Lake_build_pass=False, public_CI_pass=False), indent=2))


if __name__ == "__main__":
    main()
