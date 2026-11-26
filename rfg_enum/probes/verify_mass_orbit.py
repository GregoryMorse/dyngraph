"""Independent controls for a zero-extra mass-only focus-shape DP."""

from pathlib import Path
import sys
import time

STAGE = Path(__file__).resolve().parent
REPO = STAGE.parents[1]
sys.path[:0] = [str(STAGE), str(REPO),
                str(REPO / "rfg_enum" / "probes")]

from rfg_enum import core
import ffd_colored_message_quotient as focus
import ffd_mass_shape as mass
import mark_poly_tower as poly

joint_cases = 0
for total in range(4):
    for ptotal in range(total + 1):
        for previous in core._ffdp_comp_table(ptotal, 4):
            for old in core._ffdp_comp_table(total - ptotal, 4):
                for targets_u in range(3):
                    for targets_np in range(3):
                        for regime in ('U', 'P', '-'):
                            expected = {}
                            prior_rows = core._ffdp_stat_population_transitions(
                                previous, targets_u, regime == 'U')
                            older_rows = core._ffdp_stat_population_transitions(
                                old, targets_u + targets_np,
                                regime in ('U', 'P'))
                            for pc, prin, pmult, _ in prior_rows:
                                for oc, orin, omult, _ in older_rows:
                                    merged = tuple(pc[i] + oc[i]
                                                   for i in range(4))
                                    key = (merged, prin + orin)
                                    expected[key] = (expected.get(key, 0)
                                                     + pmult * omult)
                            actual = {(counts, returns): value
                                      for counts, returns, value in
                                      mass._joint_mass_transitions(
                                          previous, old, targets_u,
                                          targets_np, regime)}
                            assert actual == {k: v for k, v in
                                              expected.items() if v}
                            joint_cases += 1
print("PASS", joint_cases, "joint transition controls", flush=True)

started = time.perf_counter()
cases = 0
for width in range(6):
    for child_count in range(width + 1):
        free = width - child_count
        for embedded in range(1 << child_count):
            for required in range(1 << child_count):
                for rflag in range(min(free, 1) + 1):
                    config = (child_count, free, embedded,
                              rflag, required)
                    expected = {key: vec[0] for key, vec in
                                focus.asm_eligible_one_label(
                                    *config).items()}
                    actual = {key: vec[0] for key, vec in
                              mass.eligible_assembly(*config).items()}
                    assert actual == expected, (
                        config, set(actual) ^ set(expected))
                    cases += 1
print("PASS", cases, "assembly masses", "seconds",
      round(time.perf_counter() - started, 3), flush=True)

shape_cases = 0
for child_count in range(1, 7):
    for shape in core._ff_rooted_tree_shapes(child_count + 1):
        targets, _profile = core._ff_shape_focus_data(shape)
        predecessors = [0] * child_count
        for i, target in enumerate(targets):
            if target >= 0:
                predecessors[target] |= 1 << i
        predecessors = tuple(predecessors)
        for free in range(3):
            for rflag in range(min(free, 1) + 1):
                config = (child_count, free, rflag, predecessors)
                general = mass.mass_tree(*config)
                orbit = mass.mass_tree(*config, tree_orbits=True)
                assert orbit == general, (config, set(orbit) ^ set(general))
                shape_cases += 1
print("PASS", shape_cases, "rooted shape/orbit controls", flush=True)

focus.asm_eligible_one_label = mass.eligible_assembly
for n in range(3, 9):
    value, signed = poly.run(n, 0, validate=True)
    expected = core.count_labeled_core_fiber0_optional_signed_poly(n)
    assert signed == expected, (n, signed, expected)
print("PASS zero-extra polynomial tower through n=8")
