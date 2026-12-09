# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: cylindrical-test-curves--selection-conjugacy, cylindrical-test-curves--cross-regularity and cylindrical-test-curves--stationary-regularity

Source: `research/agents/weight_actions/cylregularity/referee/REPORT.md`

## Referee report (crref, 5 Dec 2026): `cylindrical-test-curves--selection-conjugacy`, `--cross-regularity`, `--stationary-regularity`

Transcribed by the coordinator from the referee's final message (the referee could not write this file). The
referee's own files are in `research/agents/cyl_regularity/referee/`: `crref_Check.lean`, `crref_check.log`,
`crref_CheckStationary.lean`, `crref_checkStationary.log`, `crref_collision.log`.

Coordinator's note after the report: item M6 (the two closing modules could not be imported together) was fixed by
naming the local instances of `Main.lean` and `StationaryMain.lean`; both were rebuilt strictly and the joint import
check `research/agents/cyl_regularity/coord/coord_BothCheck.lean` passes. Item L4 (the generic outgoing lemma) is
not added to the Lean; it is compiled in the referee's check 2.

### Verdict (three actions)

| Action | Verdict | Status |
|---|---|---|
| `cylindrical-test-curves--selection-conjugacy` | ACCURATE WITH WORDING | may be recorded Formalized with the reference-independent statement |
| `cylindrical-test-curves--cross-regularity` | NOT ACCURATE as proposed | stays Open; proofs go into the evidence |
| `cylindrical-test-curves--stationary-regularity` | NOT ACCURATE as proposed | stays Open; proofs go into the evidence |

The Lean is sound and the hypotheses can be met in all three cases. The difference is what the general forms of
cross and stationary need for the retained data, the families F(p*, s) built over the selected end paths. Those
hypotheses come from no proved node yet, and F(p*, s) does not exist in Lean. Separately, a Lean integration defect
was found: `CylindricalRegularity.Main` and `CylindricalRegularity.StationaryMain` could not both be imported into
one module.

### Build state and compiled checks

- **Under review:** all 24 modules (Interfaces, Assembly, Main, StationaryMain, Cross/5, Conjugacy/10,
  Stationary/5) have exit-0 strict `leanq` receipts. The source hashes, oleans and direct dependency artifacts are
  all current. Nothing was rebuilt.
- **Import collision (defect, M6 below):** importing `CylindricalRegularity.Main` and
  `CylindricalRegularity.StationaryMain` together failed. Both modules generated an instance with the same
  automatic name, `JainFirst.Unconditional.CylindricalRegularity.instChartedSpaceProdRealElemComplexVec3UnitSphereCylindricalTrace_3`
  (Main.lean:107–111, StationaryMain.lean:109–113). Evidence: `crref_collision.log`. Any module that needs both
  `crossRegularity` and `stationaryRegularity`, such as the all-strip assembly, could not import both. Fix: give
  those instances unique explicit names.
- **`crref_Check.lean`** (cross and conjugacy): strict, exit 0, receipts 17:57:44 and 18:07:44, sha256
  `31e50219…`, log `crref_check.log`. Contents:
  - 12 enforced three-axiom guards.
  - Check 1, `check_cross_of_transverse` (:80): a generic form of the cross theorem without the atlas hypothesis.
    It needs only Lagrangian embedded branes meeting transversally, finitely many baseline chords, a
    zero-Hamiltonian baseline and any admissible family. The atlas is derived with
    `exists_mixedStageCobordismRelativeFamilyUniformLabelSections`, and its window comes before the selection, the
    weight and the parameter.
  - Check 2, `check_outgoing_no_cross_generic` (:142): no outgoing strip is a cross strip, for every family over any
    baseline `NativeCylindricalEdgeFirst.data D h₀ Q c`.
  - Check 3, `check_general_form_on_retained` (:207): the general `residual_cross_levelRegular` applied to actual
    data. Height from `exists_selectedHeight_all_finite`, families from `exists_actualFamily`, selections
    `windowSelections`; every hypothesis is discharged by a proved declaration. Result: in every ball there is a
    parameter b at which every incoming cross strip is `LevelRegular`.
  - Examples: `CrossRegularity` and `SelectionConjugacy` with no hypothesis.
- **`crref_CheckStationary.lean`**: a separate file because of the collision. Strict, exit 0, 18:06:57, sha256
  `23a7b966…`, log `crref_checkStationary.log`. Contents:
  - Example: `StationaryRegularity` with no hypothesis.
  - Check 5, `check_stationary_on_retained` (:80): the general `family_stationary_levelRegular` applied to actual
    data. Inputs: the proved height, `exists_actualFamily`, the outgoing `windowSelections`, and the hypotheses
    discharged by `actualSharedData_hamiltonian`, `lower/upperEmbedding(_range, _isLagrangian)`,
    `selectedHeight_outgoing_finite`, `retained_outgoing_tangent_isCompl` and `outgoing_chord_protected`. Result: at
    every stage there is one cap, and below it, for every parameter b, every stationary strip is `LevelRegular`.
  - 8 enforced three-axiom guards: `family_stationary_levelRegular`, `stationaryRegularity`,
    `Stationary.family_stationary_cap`, `Stationary.stationaryActualRegularity`,
    `Stationary.exists_stationaryRegular_cap`, `Stationary.centreSymbol_ae_of_constant`,
    `exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights`, and check 5.

### Q1. Is the Lean what the statements say, and non-vacuous?

Yes, for all three. The details:

**Quantifier order**

- Cross, `residual_cross_levelRegular` (Main.lean:66–87): the atlas `r, η, hSec` (:69–77) comes first, then `sel`
  for all b (:79–80), then δ (:81), then `∀ᶠ b in residual` (:82). The residual set does not depend on `sel` (:88).
  The per-stage η comes before δ and b (Cross/Main.lean:221–251), and the cap is the minimum over proper stages
  (:262–265).
- Stationary, `family_stationary_levelRegular` (StationaryMain.lean:69–95): the cap `∃ β` (:81) comes before `sel`
  (:82–83), then δ < β and δ < η′, then **every** b (:84).

**"Cross" and "stationary"**

- Cross: `StripClass.cross.mem u := ¬SamePlanarEnd u` (Interfaces.lean:99–100, 115), i.e. the two constant chords
  lie over different planar points. On the incoming profile these are the strips between heights 0 and
  8R·Im(rot), in either order (Classification.lean:74–87).
- Stationary is `¬u.Nonstationary`, where Nonstationary means `∃ s s' t, u(s,t) ≠ u(s',t)` (StripCore.lean:92–94).
  With zero Hamiltonian such a strip is constant at its chord point (ConstantModel.lean:75–92).

**Hypotheses of the general forms**

- `residual_cross_levelRegular` (Main.lean:41–57) has no reference binder. Its hypotheses, with the declaration
  that discharges each one for the Cayley families:

| Hypothesis | Discharged by |
|---|---|
| window, family on `bufferedWindow W` | `bufferedWindow` (Visits.lean:40) |
| zero-Hamiltonian baseline | `actualSharedData_hamiltonian` (rfl); in general `NativeCylindricalEdgeFirst.data_hamiltonian` (EdgeFirstSplitData.lean:181) |
| the family `F` | `exists_actualFamily` (AdmissibleFamily.lean:195); in general `exists_family` (:108) |
| smooth embeddings with the right ranges | `lowerEmbedding(_range)`, `upperEmbedding(_range)` |
| finitely many baseline incoming chords | `selectedHeight_incoming_finite` (SelectedHeight.lean:118) |
| atlas `hSec` | `Cross.incoming_physicalSections` (Atlas.lean:73–139); uses `retained_incoming_tangent_isCompl` at :132 |
| `sel` | `windowSelections` (Assembly.lean:193) |
| 0 < δ < min(η, η′) | the cap |

- `family_stationary_levelRegular` works for any window and any sets L₀, L₁. Its hypotheses: zero-Hamiltonian
  baseline, a `Family`, Lagrangian embeddings with their ranges, finitely many baseline chords, `hTrans`
  (transversality at every intersection point), and `hProt` (baseline chords avoid the closure of the free region).
  For the Cayley families they are discharged at Stationary/Main.lean:160–238.

**The charts match.** For cross, the Sard–Smale conclusion (Cross/Main.lean:114–115) has exactly the type the
conjugacy hypothesis expects (Conjugacy/Main.lean:66–67): same strip, embeddings, branes and δ. Stationary feeds the
same conjugacy (StationaryMain.lean:94). Lean accepts both compositions.

**Conjugacy.** Conjugacy/Main.lean:63–71 and Bridge.lean:100–114 hold for any zero-Hamiltonian datum on
`CobordismFixedBoundaryAmbient (D → UnitSphere)`, any embeddings and any selection. The only hypotheses are zero
Hamiltonian and 0 < δ < η. The isometric differential is a proved lemma, and the Fredholm property comes from the
selection's own certificate.

**The stationary claim for every parameter is correct.** It is proved for every b (StationaryMain.lean:84;
Main.lean:260, 265, via `Eventually.of_forall`). Mathematically: a stationary strip is constant at a chord point,
chord lines are frozen (`hProt` plus `Family.frozen`), so every member has the same end operator there.

**Constant model: sound** (Family.lean:83–132)

- The map is constant: Family.lean:111.
- In the identity frame (ConstantModel.lean:106–114) the centre symbol is, almost everywhere,
  `q.2.1 + J(t, x₀) q.2.2` (`centreSymbol_ae_of_constant`, :255–404). The principal part is the physical end
  complex structure (:275–302). The zeroth-order derivative vanishes because the readout is constant along the time
  line (`readout_line_vanish`, :303–390), matching ∂ₜu = 0 and H = 0.
- The trace planes equal the physical endpoint planes, by injectivity of the embeddings (:157–185).
- `C.linearization = stripJetOperator δ planes 4 C.centreSymbol = S` (Family.lean:122–131), invertible on equal
  planes, so onto. This is then realized as a chart (Realization.lean:70–132).
- This matches the manuscript's stationary paragraph: a constant operator with transverse Lagrangian boundary
  planes, invertible below the angular gap.

**The end-weight window is uniform in the member b.** In
`exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights` (FramedEndWeights.lean:60–100), S d is chosen
before k, η is a minimum over the finite carrier of the baseline windows, and `hJ` uses `hFrozen` on the chord
lines. However, the stationary cap is min(family Fredholm window, end-weight window) (Family.lean:105–109). The
edits' wording "cap comes from the end-weight window" omits the Fredholm part.

**Gap in the cross general form.** It covers only the incoming profile. For the outgoing profile the project has
`samePlanarEnd_of_outgoing`, which needs the hypothesis `hJ` (Classification.lean:95–118), plus an instance only
for the Cayley `ActualFamily` (:136). Check 2 closes this generically.

### Q2. Status under the design decision

- **selection-conjugacy: Formalized is honest.** The statement covers every zero-Hamiltonian datum. Its only data
  hypothesis holds by construction (rfl) for every baseline built by `NativeCylindricalEdgeFirst.data`, so for
  every member of every admissible family over one. The decision reuses exactly these construction layers. So the
  statement is already proved for the new references, and nothing is hidden.
- **cross-regularity and stationary-regularity: must stay Open.** Both committed statements are about the retained
  families F(p*, s), so they are "generalized active statements". Re-scoping them to conditional lemmas so they can
  be recorded as Formalized conflicts with the binding decision ("stays Open until proved for the new
  references"), the node policy ("A narrower proved implication does not close an unmet geometric construction")
  and lane RULES rule 2 (one statement about the same retained data; hypotheses only from proved nodes). This also
  matches the earlier precedent in `edits_stationary.py`, where a proved implication was recorded in an Open
  action.
- **What the generalized cylinder would have to supply** for F(p*, s). Of the general forms' hypotheses:
  - Automatic, no hidden construction: zero Hamiltonian (from the constructor); the outgoing claim with exterior J
    (check 2); chord protection, for lower sides on the test graph; existence of a `Family` (`exists_family`).
  - Not supplied by any proved node: the Lagrangian embedding of the moved lower set of Q(p*); the finite baseline
    chord carrier; transversality of the two sides at the chords. By check 1 this is all the atlas needs.

  None of these is a new kind of construction; all are obligations of `--aligned-reference-cylinder`. That record
  names brane attachment and finite chord carriers, but it does **not** name the transversality or the atlas.
- **Weight order.** δ is fixed before p* (decision: "weight precedes both regular selections"; manuscript: "This
  weight is fixed for the whole family"). Both general forms give a cap per family indexed by b only. Applying them
  to F(p*, s) at the retained weight needs windows common to all (p, b). For stationary this is attainable:
  `exists_stationaryRegular_cap` accepts any parameter type, the end window depends only on J along the chord lines
  (fixed by the chord germs), and `--aligned-reference-cylinder` promises Fredholm windows common to all (p, b). It
  still has to be done and recorded.
- **The proposed assumptions contradict the arrow removal.** For both actions the proposed text says the general
  form "applies once `--aligned-reference-cylinder` supplies …", yet the edits remove that very arrow. With both
  removals, `--all-strip-regularity` would reach `--aligned-reference-cylinder` only through
  `--diagonal-regularity`.

### Q3. Arrows

- **selection-conjugacy** (committed inputs `actual-brane-attachment`, `all-strip-fredholm`): neither is used by
  `levelRegular_of_actualStripStateRegular` (embeddings and selection are arbitrary) nor by `selectionConjugacy`.
  Remove both.
- **cross-regularity:** used by the general proof: `admissible-perturbations` (Family fields,
  `crossIncoming_free_visit`) and `selection-conjugacy`. Used only by the Cayley instance: `all-strip-fredholm`
  (Atlas.lean:132), `whole-cylindrical-chords-finite` (Cross/Main.lean:241). Needed for the action on F(p*, s):
  `aligned-reference-cylinder`. Keep it.
- **stationary-regularity:**
  - `common-spectral-weight` is **not used**. Its statement (compact spectral gaps of the end data,
    `EndSpectralRealization`) does not occur in the proof. The cap comes from
    `exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights` (FramedEndWeights.lean, a file listed in
    no node) and from `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` (a file of
    `all-strip-fredholm`). The Cayley instance uses `retained_*_tangent_isCompl` from
    CylindricalGraphFredholmTransversality.lean, which `all-strip-fredholm`'s evidence claims as its own supporting
    construction. Remove the arrow.
  - Keep `all-strip-fredholm` (family Fredholm window), `selection-conjugacy` (StationaryMain.lean:94) and
    `aligned-reference-cylinder`.
  - `admissible-perturbations` is used through the Family fields (Stationary/Main.lean:99–124) but is only a
    transitive input.
- **If cross or stationary were nevertheless recorded as lemmas without that arrow,** `--all-strip-regularity`
  would need a direct arrow from `--aligned-reference-cylinder`.

### Q4. Required changes

- **H1 (cross and stationary):** status stays `open`. Drop `"status": "proved"` and `needs_remove: [CYL]`. Keep the
  statements about F(p*, s) (tightened below) and put the proofs in the evidence.
- **H2 (only if H1 is overridden, which the referee does not accept because it contradicts the binding decision):**
  a direct arrow `aligned-reference-cylinder → all-strip-regularity`; the outgoing clause of cross, with its
  hypothesis, in the statement; the Cayley instances moved to the evidence; the (p, b)-uniform windows named in
  `--aligned-reference-cylinder`.
- **H3 (cross and stationary):** the assumptions must state that the retained δ lies below windows common to all
  (p, b): the atlas window for cross; the Fredholm and end-weight windows for stationary.
- **M1 (adjacent record `--aligned-reference-cylinder`, statement):** append "…, transverse intersection of the
  literal lower and upper Lagrangian embeddings at every baseline chord, and the physical-section atlas of every
  strip of every member F(p, s)(b) in one window common to all parameters (p, b)."
- **M2 (conjugacy):** remove both input arrows.
- **M3 (conjugacy evidence):** describe `selectionConjugacy` as "the instance over the Cayley seed references", not
  as "the retained families".
- **M4 (stationary):** remove the `common-spectral-weight` arrow.
- **M5 (stationary assumptions):** correct the cap description to "the minimum of the family Fredholm window and
  the physical end-weight window, both uniform in b".
- **M6 (Lean):** give unique explicit names to the local instances at Main.lean:107–111 and
  StationaryMain.lean:109–113.
- **L1 (conjugacy assumptions):** the isometric differential and the Fredholm property are not hypotheses; reword.
- **L2 (cross):** optionally drop the `all-strip-fredholm` and `whole-cylindrical-chords-finite` arrows.
- **L3:** optionally add `admissible-perturbations` as an input of stationary.
- **L4 (Lean):** add check 2 as a generic lemma in `Cross/Classification.lean`.
- **L5 (edits module):** add `Cross.samePlanarEnd_of_outgoing` and `Cross.incoming_physicalSections` to THEOREMS;
  the REFEREE file must hold this report.

### Accepted record text

#### selection-conjugacy (Formalized)

- **title:** Transfer regularity between charts
- **statement:** For every finite index set D, every strip datum A with zero Hamiltonian on the fixed-boundary
  cylindrical ambient (ℂ × S² × S²) × (S²)^D with its product form, any two smoothly embedded boundary branes with
  ranges L₀, L₁, every selection of the cross-block type on A in a window (r, η), every weight 0 < δ < η and every
  strip u of A from L₀ to L₁: if the weighted linearization of u is surjective in some realized native chart with
  the two literal embedding branes, then the certified weighted linearization of the selection at u and δ is
  surjective (CrossBlock.LevelRegular). In particular this holds for every member of every admissible cylindrical
  family over a baseline of the generic constructor NativeCylindricalEdgeFirst.data, whose Hamiltonian is zero by
  construction.
- **assumptions:** Hypotheses: zero Hamiltonian of A; 0 < δ < η. Same strip, same boundary embeddings, same weight;
  nothing is re-selected. Nothing about the end reference paths, the height, the family or the origin of the
  selection is used; the isometric differential of the ambient inclusion is proved and the Fredholm property is the
  selection's own certificate. The statement applies unchanged to the members F(p, s)(b) over the selected end
  paths once those families exist; constructing them is cylindrical-test-curves--aligned-reference-cylinder, not
  this action.
- **evidence:** the edits text, with the instance sentence replaced by "selectionConjugacy (Conjugacy/Main.lean) is
  the instance over the Cayley seed references (SelectionConjugacy of Interfaces.lean, no hypothesis); it is not
  the retained datum of the full proof", plus a reference to the referee check (crref).
- **needs:** none.

#### cross-regularity (Open)

- **title:** unchanged.
- **statement:** For the retained admissible families F(p*, s) over the selected end paths and the retained weight
  δ: for every member selection fixed before the parameter in a window (r, η) with δ < η, residually many
  parameters b make every cross strip of F(p*, s)(b) — a strip whose two chords lie over different planar points —
  CrossBlock.LevelRegular for that selection at δ, for the outgoing profile at every stage and the incoming profile
  at the proper stages (edge ∉ s).
- **assumptions:** the committed text, plus: "The general theorem applies to F(p*, s) once
  cylindrical-test-curves--aligned-reference-cylinder supplies a baseline of the generic constructor (zero
  Hamiltonian and planar block i, automatic), the literal Lagrangian embeddings of the incoming lower graph and of
  the upper trace with their ranges, finitely many baseline incoming chords, and transverse intersection of the two
  embeddings at every baseline incoming chord, hence the physical-section atlas in one window common to all
  parameters (p, b), below which the retained δ is chosen. The outgoing profile has no cross strip for every family
  over such a baseline."
- **evidence:** replace "Not proved (…)" by: "Proved in general form, not yet for the selected end paths:
  residual_cross_levelRegular (CylindricalRegularity/Main.lean) — for every admissible family on the buffered
  window over a zero-Hamiltonian baseline, with literal smooth embeddings of the incoming lower graph and the upper
  trace, finitely many baseline incoming chords and a physical-section atlas in one window (r, η) for every strip
  of every member, every member selection in (r′, η′) and every 0 < δ < min(η, η′), residually many b make every
  incoming cross strip regular for the selection; Cross.residual_cross_of_atlas then
  Conjugacy.levelRegular_of_actualStripStateRegular. Outgoing: Cross.samePlanarEnd_of_outgoing. Instance over the
  Cayley seed references, no hypothesis: crossRegularity (Cross.crossActualRegularity,
  Cross.incoming_physicalSections). Remaining: the hypotheses for F(p*, s) (aligned-reference-cylinder) with windows
  common to all (p, b). Strict builds with receipts; three-axiom guards; referee check crref."
- **needs:** keep `admissible-perturbations`, `selection-conjugacy`, `aligned-reference-cylinder`. Dropping the
  other two is optional (L2).

#### stationary-regularity (Open)

- **title:** Regularize stationary strips (unchanged).
- **statement:** For the retained admissible families F(p*, s) over the selected end paths there is one cap β > 0,
  fixed before the selections and the parameter, such that for every weight 0 < δ < β, every member selection in a
  window (r, η) with δ < η and every parameter b, every stationary strip of F(p*, s)(b) is CrossBlock.LevelRegular
  for the selection at δ, for the outgoing profile at every stage and the incoming profile at the proper stages
  (edge ∉ s).
- **assumptions:** the committed text, plus: "Every parameter b, not only a residual set. The general theorem
  applies to F(p*, s) once cylindrical-test-curves--aligned-reference-cylinder supplies a baseline of the generic
  constructor (zero Hamiltonian automatic), the literal Lagrangian embeddings with their ranges, finitely many
  baseline chords and transverse intersection of the two embeddings at every intersection point; chord protection
  is automatic for lower sides on the test graphs. The cap is the minimum of the family Fredholm window and the
  physical end-weight window at the chord points, both uniform in b; since the retained δ is chosen before p*, both
  are taken over the (p, b)-family (exists_stationaryRegular_cap accepts any parameter type)."
- **evidence:** replace "Not proved. …" by: "Proved in general form, not yet for the selected end paths:
  family_stationary_levelRegular (StationaryMain.lean) — for every admissible family over a zero-Hamiltonian
  baseline with Lagrangian embedded sides meeting transversally, finitely many baseline chords and chords outside
  the closure of the free region: one cap before the selection; below it and inside the selection window every
  stationary strip of every member is regular. Route: Stationary.family_stationary_cap →
  exists_stationaryRegular_cap: a stationary zero-H strip is constant at its chord point; in the identity frame the
  centre symbol is the end model ∂ₛ + J(t, x₀)∂ₜ with vanishing zeroth-order part, on the physical endpoint planes
  (ConstantModel.lean); the end operator is invertible below
  exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights; an onto linearization gives a realized chart
  (Realization.lean); then Conjugacy.levelRegular_of_actualStripStateRegular. Instance over the Cayley seed
  references, no hypothesis: stationaryRegularity (Stationary.stationaryActualRegularity). Remaining: the
  hypotheses for F(p*, s) and the (p, b)-uniform cap (aligned-reference-cylinder). Strict builds with receipts;
  three-axiom guards; referee check crref (crref_CheckStationary.lean)."
- **needs:** `all-strip-fredholm`, `selection-conjugacy`, `aligned-reference-cylinder`. Remove
  `common-spectral-weight`.

Nothing outside `research/agents/cyl_regularity/referee/` was written by the referee, and no git command that
changes anything was run.
