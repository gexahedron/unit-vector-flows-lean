# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--end-data-regularity

Source: `research/agents/weight_actions/cylenddata/referee5/REPORT.md`

## Referee report `etref` (5 Dec 2026): `cylindrical-test-curves--end-data-regularity`

Transcribed by the coordinator from the referee's final message, condensed, with every verdict, required change and
replacement decision kept. The referee's own files are `research/agents/cyl_end_data/selection/referee/etref_Check.lean`
(388 lines) and `etref_check.log`.

### Verdict

- **Q1.** The Lean says what the proposed ∀-form statement says, and it is not vacuous. No discrepancy between the
  Lean and the proposed statement; wording problems in the record text only (M2, L1, L6).
- **Q2.** Record it as **Formalized in the ∀-form** (proposal B). The retitle is acceptable; the consumers lose
  nothing. H1 and M1–M4 must go into the same edit.
- **Q3.** Inputs: `end-perturbations`, `false-end-residual-regularity`, `image-end-residual-regularity`. Removing
  `end-family-weight-cap` is right; `diagonal-regularity` and `end-blocks` take it directly. No other arrow is needed.

### Compiled check

`leanq check --agent etref` passed strict with exit 0, no output and no warnings (receipt 21:10:03). One module
imports `Selection.Main`, `FalseEnd.Main`, `ImageEnd.Main`, `Escape.Main`, `Boundary.Main` and
`CylindricalRegularity.Interfaces` together with no clash. No `sorry`, no new axiom; 28 enforced guards, all
`[propext, Classical.choice, Quot.sound]`.

Upstream guards (20): `Selection.endTupleResidual`, `endTupleWeightCap`, `endTupleResidual_of_collarEscapes`,
`endTuple_at_height`, `usedEndIndices_eq`, `endTupleRegular_iff_false_image`, `exists_endTupleRegular_mem_open`,
`exists_endTupleRegular_mem_ball`, `endTupleRegular_iff_endDataRegular_of_seed`,
`endTupleRegular_zero_iff_endDataRegular`; `FalseEnd.falseEndResidualRegularity`, `falseEndRegular_allStages`,
`falseEndWeightCap`; `ImageEnd.imageEndResidualRegularity`, `imageEndRegular_allStages`, `imageEndWeightCap`;
`Escape.escapeNeighbourhood`, `smallCollars`, `endPerturbations`,
`Boundary.exists_manuscriptHeight_smallCollar_endFamilies`.

Own theorems (8 guards):

- `etref_tuple_iff_used`, with the referee's own per-index predicate and its own proof that the range of
  `endIndex edge` is exactly `{i | i.2 = false ∨ edge ∈ i.1}` (not using `usedEndIndices_eq`): `EndTupleRegular` is
  regularity at every index of that set.
- `etref_record`: the proposed statement in the referee's words (visits at the used index set for every p, the two
  weight properties as two hypotheses, conclusion at every used index), from `endTupleResidual`.
- `etref_direct`: the same statement proved again straight from `falseEndRegular_allStages` and
  `imageEndRegular_allStages`, bypassing `Selection`.
- `etref_chain`: at any height with `hEnd`, `hFinite`, no selector: `escapeNeighbourhood` gives N; every collar
  U ⊆ N; β from `endTupleWeightCap`; every end family Q over U; every δ in (0, β): both weight properties and one
  residual set of p on which every nonstationary strip at every `endIndex edge s k` is `ActualStripStateRegular`.
  The visits come from `CollarEscapes`; they are not assumed.
- `etref_weight_univ`, `etref_visits_univ`: both weight properties hold below a positive cap even at the collar
  `univ`, where every family is constant, and at `univ` the visits force every end strip to be stationary. So the
  weight is not regularity in disguise, and the visits (supplied only by the escape collar) carry the content.
- `etref_nonvacuous`: one selector invocation, for non-vacuity only: N, a collar U ⊆ N, a family Q with
  `EndMembers`, a δ > 0 with both weight properties, and in every ball about 0 a parameter regular at every used
  index; at the literal index `(univ, true)` regularity is unfolded to a realized section chart with zero section
  and onto derivative.
- `etref_seed_shape_zero`: at a member equal to the seed (p = 0 under `EndMembers`), `EndTupleRegular` is exactly
  the seed-typed `CylindricalRegularity.EndDataRegular` (Interfaces.lean:326).

### Q1 — the Lean matches the statement and is non-vacuous

- `EndTupleResidual` (`Selection/Interfaces.lean`): height a; `hEnd`, `hFinite` at every index; U with
  `EndCollar`; Q; visits ∀ p s k at `endIndex edge s k`; δ with `EndTupleWeight`; then `∀ᶠ p in residual`. The
  ∀ s, k are inside the residual set: one set for all stages and all three ends. Manuscript structures.
- Indices: `endIndex e s = ![(insert e s, true), (s, false), (insert e s, false)]`
  (`NativeCylindricalOriginalEndSplitData.lean:267`); the range is exactly the false indices plus the true indices
  containing the edge. Every used index is covered; the unused true indices are not.
- Branes: `graphBranes G φ vertex` and the literal `nativeTraceEndStageBrane … (endIndex edge s k)`; original
  frame; the same strip of `Q.data p i`; the given δ.
- `EndTupleWeight` is `FalseEndWeight ∧ ImageEndWeight`: admissibility, Fredholm and decay properties, no
  surjectivity; both include 0 < δ; satisfiable below β(a, U) (`endTupleWeightCap`, Main.lean:247).
- Visits: for every p, at the used indices only (weaker than `CollarEscapes`); derivable from proved
  declarations (`endTupleResidual_of_collarEscapes`, Main.lean:257).
- No height selector in Interfaces.lean or Main.lean; only the Audit's non-vacuity example uses one.
- Record-text discrepancies: (1) the cap in `endTuple_at_height` is the end cap β(a, U), not the cap of
  `end-family-weight-cap` (M2); (2) the evidence must cite `endTupleResidual_of_collarEscapes` (M2); (3) `hEnd`,
  `hFinite` are needed by the proof only at the false and image indices but required at every index — harmless,
  must be stated (M1); (4) "members have the visits" means every parameter p (L1); (5) the module docstring of
  `Selection/Interfaces.lean` quoted the superseded record (L6; fixed by the coordinator before publication, the
  three modules and the referee's check rebuilt).

### Q2 — status: Formalized in the ∀-form

- Owner rule of 5 Dec: the proof of `endTupleResidual` does not use `end-family-weight-cap`; it takes the two
  weight properties as a defined hypothesis that is not regularity. So the arrow goes, and the consumers that use
  the retained weight take it.
- All inputs are Formalized.
- "A narrower proved implication does not close an unmet geometric construction": the unmet construction is the
  combined cap (joint (p, b) Fredholm windows, member end gaps, planar gap, continuation cap). It stays Open in its
  own node and stays upstream of every node that uses the retained weight; after the change the cap's transitive
  consumers lose only `end-data-regularity` itself and all nodes stay reachable from the target.
- Choosing p* is not a construction: it is a Baire density step, proved by `exists_endTupleRegular_mem_open` and
  `exists_endTupleRegular_mem_ball`.
- Same pattern as the two input actions; the decision's form "0 < δ < β ⟹ residual" (consult 022) is recovered by
  composing with the cap's statement.
- Keeping it Open would keep a fully proved statement Open whose only remaining obligation belongs to another
  node.
- Nothing is lost for the consumers: one residual set for all used indices; the retained δ has both properties by
  the cap's statement; any family over any collar inside N has the visits; p* can be taken in any ball about 0;
  further genericity can be intersected in later.
- Condition: the same-witness rule must be stated in the record — p* is chosen once by the consumers (M1).

### Q3 — arrows

Keep `end-perturbations`, `false-end-residual-regularity`, `image-end-residual-regularity`. Remove
`end-family-weight-cap`. Not needed: `end-escape-collar` (the proof does not use `escapeNeighbourhood`),
`false-end-weight-cap`, `image-end-weight-cap` (`endTupleWeightCap` is evidence for the cap node),
`fixed-boundary-structures`. `diagonal-regularity` and `end-blocks` take the cap directly. Optional, outside this
edit: `all-strip-regularity` could also take it. Pre-existing gap for the cross-regularity lane (L8):
`cross-regularity` names "the retained weight δ" and "the selected end paths" but has neither the cap nor
`end-data-regularity` upstream.

### Q4 — required changes (all applied to `edits_cylselection.py`)

- **H1.** The `checks` field must be triples (path, name, text); replaced by eight entries (`EndTupleResidual`,
  `EndTupleRegular`, `EndTupleWeight`, `endTupleResidual`, `usedEndIndices_eq`, `endTupleRegular_iff_false_image`,
  `endTupleResidual_of_collarEscapes`, `exists_endTupleRegular_mem_ball`).
- **M1.** Assumptions: say who supplies each hypothesis (end hypotheses from the common height; visits from the
  escape property; the two weight properties from the statement of the cap), that the weight properties are not
  regularity, and that p* is chosen once by the consumers in the residual set.
- **M2.** Evidence: name the end cap β(a, U) and say it is not the cap of `end-family-weight-cap`; cite
  `endTupleResidual_of_collarEscapes`, `EndDataRegular` at :326 and the audit.
- **M3.** Appended evidence on the cap: only the part giving the retained weight the two end weight properties is
  proved; its minimum with the joint Fredholm windows, the member end gaps, the planar gap and the continuation
  cap is not formalized.
- **M4.** In the assumptions of the false-end and image-end regularity actions replace "the tuple selection over
  all indices is end-data-regularity." by "one residual set for every used end index, false and outgoing-image
  together, is end-data-regularity." The phrase in `end-perturbations` remains accurate.
- **L1.** Statement: "whose members Q(p), for every parameter p, have the visits of the escape collar at every end
  index used by the cylinder"; "a regular parameter exists in every nonempty open set of parameters".
- **L2.** Title kept: "Regularize the whole end tuple residually".
- **L3.** THEOREMS: add `endTupleResidual_of_collarEscapes` and `exists_endTupleRegular_mem_open`.
- **L4.** Files: add the interface files of the statement's definitions.
- **L5.** Append to both consumers: the action is Formalized in ∀-form; the consumer applies it at the retained
  weight of the cap, now a direct input, with the one p* that the final assembly chooses in its residual set.
- **L6.** Docstring of `Selection/Interfaces.lean` (fixed).
- **L7.** The referee file must hold this report.

No change to the Lean statements or proofs is required.
