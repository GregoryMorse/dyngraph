# Vacuity of the `Configuration Nat` development (found and repaired 2026-10-22)

`LNF/Irreducible/JungleNatEmpty.lean` proves `jungle_nat_empty : LNF.Jungle Nat -> False`
(and `configuration_nat_empty`): the library `Jungle` forces the virtual root's interval to contain
the injective preorder numbers of every real vertex, which is impossible for an infinite vertex type.
Every theorem of `LNF/Irreducible/*` stated over `LNF.Configuration Nat` was therefore vacuously true.

Repair: `LNF/Irreducible/NJungle.lean` defines `NJungle V` / `NConf V`, the same data and axioms as
`Jungle`/`Configuration` except that the virtual root's interval lies to the left of all real
intervals (`root_left`) instead of containing them, and ancestry-by-intervals is stated for real
vertices.  `AncO` treats `none` as the ancestor of everything by definition.  `njungle_star` and
`nconf_star` show `NJungle Nat` / `NConf Nat` are inhabited.  All irreducible modules were migrated
(`LNF.Configuration Nat` -> `NConf Nat`, `Jungle Nat` -> `NJungle Nat`, library jungle lemmas ->
their primed `NJungle` versions) and compile.  The reducible development is generic in the vertex
type and unchanged.

Remaining caveat: inhabitation of the hypotheses of the individual theorems (e.g. non-trivial
insertion settings) is only witnessed on small examples; `SpaceFamily.lean` is intended to supply a
genuine nontrivial instance.  The root module `LNF` cannot be elaborated under the local memory
guard (it fails to read the 1500 imported .olean files at once); every module is checked
individually.

Non-vacuity witness: `NonVacuity.lean` proves `insSet_star : InsSet nconf_star starPost' [0,1] [1,0] 1 0`
(star jungle over Nat, cross-edge insertion `1 -> 0`), so the insertion setting's hypotheses are
satisfiable.

Integration note2026-10-22: the combined development now passed an independent
full pinned Lean audit in a bounded server workspace. The local full-import RAM
blocker remains historical evidence; the NJungle/NConf repair and its scope
qualifications are preserved. See MERGE_20261022_REVIEW.md.
