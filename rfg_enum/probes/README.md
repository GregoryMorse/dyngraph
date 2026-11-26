# Proof probes and sweep drivers (2026-07-15 proof session)

- `proof_probe.py` -- machine checks behind the dominator-calculus
  proofs: T1 the hierarchy theorem in its exact stated form (recursive
  unique targets, header dominance, SCC coincidence), T2 the co-cone
  wall fact of the focus-orbit proof, T3 the peel/RET gap scenario
  (zero instances), T4 SEM reversal-invariance.  All n <= 5, zero
  exceptions.
- `peel_probe.py` -- frequency table of the peel(=>) sub-configurations
  that guided the escape lemma ("h not in T' implies b reaches no exit
  inside B - x").
- `sese_probe.py` -- SESE collapse certification extended to m = 6
  (all 500,916 everywhere-valid strong digraphs, zero two-exit blocks)
  plus the falsification of the out-degree-1/in-degree-1 local lemma.
- `sese_proof_probe.py` -- verification of the SESE PROOF (the
  unique-return lemma's root-switch argument): Step-1 choice exists,
  the constructed SCC of x at the switched root carries two entry
  targets, and the independent T1/T2 oracle confirms irreducibility
  there; exhaustive m <= 5 (1,326,975 pure-form instances) plus a
  745k-strong n = 6 sample, ALL-OK.
- `edge_perturb_probe.py` -- the one-edge perturbation corollaries:
  deletion monotonicity and back-edge (v dom u) insertion safety,
  exhaustive over all flow graphs n <= 5 at all roots (6.4M deletions,
  3.5M insertions), ALL-OK; also counts the 2.9M insertions showing
  the dominance condition is not necessary.
- `vhd9.py` -- the n = 9 valid-header distribution run (R_s(9) in
  parallel; N_1 = 0, N_9 = V_all(9), mass = A003030(9) all emerge).
- `deg_sweep.py` / `merge_tabs.py` -- parallel degree-table sweep and
  the merger that populates s_core_degree_tables.json /
  ffd_asm_tables.json / ff_asm_tables.json.
- `pointed_ci.gp` -- independent PARI/GP cross-check of the four
  pointed/loop cycle-index OEIS proposals (the exact programs shipped
  in their PROG sections) on Andrew Howroyd's A350794 library; all
  four digit-exact against the b-files to n = 8, and the loopless
  pointed run reproduces A351052, independently confirming the
  loop-encoding bijection.  Requires downloading a350794_1.txt (the
  "PARI Program" link of OEIS A350794) next to the script.
