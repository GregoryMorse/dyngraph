"""Authenticate historical port configs and the separately checked release.

The archived bytes must match the unchanged PORT_MANIFEST. The live configs
must separately pass the selected profile validator. Repaired profiles require
their own fresh source build; historical receipts are never relabeled. No
public CI or registry acceptance is inferred from either local route.
"""
from __future__ import annotations

import hashlib
import importlib
import json
from pathlib import Path
import sys
import tomllib


CONFIGS = ("lakefile.toml", "lake-manifest.json")


def _configuration_semantics(original: dict, current: dict) -> None:
    """Permit only the explicitly reviewed linked-library packaging delta."""
    assert set(original) == {"name", "version", "defaultTargets", "lean_lib"}
    assert set(current) == set(original) | {"require"}
    assert current["name"] == original["name"] == "enumFormal"
    assert current["version"] == original["version"] == "0.1.0"
    assert original["defaultTargets"] == ["DyngraphFormal"]
    referee = any(lib['name'] == 'EnumReferee' for lib in current['lean_lib'])
    assert current["defaultTargets"] == (["EnumReferee"] if referee else ["EnumLinkedGrouped"])
    assert len(original["lean_lib"]) == 2
    assert [lib["name"] for lib in original["lean_lib"]] == ["DyngraphFormal", "Challenge"]
    assert current["lean_lib"][:2] == original["lean_lib"], "Original proof roots or options changed"
    expected_libraries = [
        ("EnumLinkedGrouped", "development/grouped_statement"),
        ("EnumLinkedPart1", "development/grouped_statement/arithmetic_theory"),
        ("EnumLinkedPart2", "development/grouped_statement/rebalanced_companions"),
    ]
    if referee:
        expected_libraries += [
            ("EnumRefereeInspectors", "development/grouped_statement"),
            ("EnumReferee", "development/referee_revision")]
    assert [(lib["name"], lib["srcDir"]) for lib in current["lean_lib"][2:]] == expected_libraries
    assert current["require"] == [{"name": "mathlib",
        "git": "https://github.com/leanprover-community/mathlib4.git",
        "rev": "c55e6e786f49471c72fbddbec5415808896aec1e"}]


def verified_build_configuration(root: Path, generated: dict) -> dict:
    def digest(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    archive = root / "evidence/port_config"
    for name in CONFIGS:
        assert digest(archive / (name + ".txt")) == generated[name], (name, "Changed historical port config")
    _configuration_semantics(
        tomllib.loads((archive / "lakefile.toml.txt").read_text(encoding="utf-8")),
        tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8")))
    old_lock = json.loads((archive / "lake-manifest.json.txt").read_text(encoding="utf-8"))
    assert old_lock == {"version": "1.2.0", "packagesDir": ".lake/packages",
        "packages": [], "name": "enumFormal", "lakeDir": ".lake", "fixedToolchain": False}

    # Reuse the full source/coverage/official-check/config validator, not just
    # the historical success flag. It authenticates live hashes and revisions.
    previous_path = sys.path[:]
    try:
        sys.path.insert(0, str(root / "scripts"))
        current_referee = (root / 'palomar/ACTIVE_RELEASE.json').is_file()
        validation = importlib.import_module(
            'rfg_enum.validate_referee_release' if current_referee else 'validate_linked_release').validate()
    finally:
        sys.path[:] = previous_path
    assert validation["all_three_source_bound_Comparator_Lean_NanoDa_pass"]
    assert validation["release_source_layout_complete"]
    assert validation["canonical_Lake_configuration_load_pass"]
    assert not validation["public_CI_pass"]
    manifest = 'palomar/REFEREE_RELEASE.json' if current_referee else 'palomar/LINKED_RELEASE.json'
    return {
        "historical_configs": {name: {"path": "evidence/port_config/" + name + ".txt",
            "sha256": generated[name]} for name in CONFIGS},
        "current_configs_sha256": {name: digest(root / name) for name in CONFIGS},
        "original_proof_library_roots_and_options_unchanged": True,
        "linked_release_manifest_sha256": digest(root / manifest),
        "configuration_loader_report_sha256": digest(root / ('development/referee_revision/evidence/REFEREE_LAKE_CONFIGURATION_REPORT.json'
            if current_referee else 'palomar/LAKE_CONFIGURATION_REPORT.json')),
        "checked_linked_profile_layout": True,
        "fresh_proof_build_or_public_CI_claimed": validation['clean_Lake_build_pass'],
        "fresh_enum_build_verified": validation['clean_Lake_build_pass'],
        "public_CI_pass": False,
    }
