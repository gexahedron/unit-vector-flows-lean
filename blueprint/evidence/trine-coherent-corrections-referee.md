# Statement referee reports of the Claude lane

Tracked copies of the reports cited by the blueprint records of this lane (the `research/` folder is not tracked). Sources are named above each report.


---

## Referee: strip-gluing--trine-coherent-corrections

Source: `research/agents/weight_actions/trinecoherent/referee/REPORT.md`

## Referee report: the coherent local-S correction family

**Action:** `strip-gluing--trine-coherent-corrections`.
**Date:** 6 December 2026. **Referee:** `tccref`, an independent agent that did not write the Lean under review
and compiled its own check.

> Transcription note. The referee cannot write report files; this is the coordinator's transcription of the
> report it handed back, in its wording. Its notes and its compiled check are in the lane folder
> `research/agents/trine_coherent_corrections/referee/` (not tracked); the check file is copied next to this
> report in the lane's working folder. The corrections it required are applied in the published record; see the
> list at the end.

### Verdict

**Conditional is justified once two M changes are made** (M1: the `conditionalOn` text; M2: the counts and files
after the addendum). **Formalized is not justified:** the one input, `uniform-right-inverse--trine-phase-slice`,
is Open on origin/main `90e1dd7` (confirmed with `ls-remote`). No theorem in the checkout discharges the premise;
there is no `NativeTrinePhysicalPhaseSliceInverse*` file, only the unrelated
`CobordismFixedBoundaryTraceSliceInverse.lean`. The action does not need to stay Open. There is no H finding.

### A. The family against the recorded statement (`Interfaces.lean:271–314`)

Every clause of the record has a field, and nothing is weakened or chosen again.

- **Constants:** one `radius` (positive), one `bound` (positive) and one `neck` for the whole carrier (`:274–278`).
  They are scalars, not per member.
- **Neck:** `original_neck_le`, `parameter_neck_le` and `slice_neck_le` (`:279–281`) put N past `A.neck`, past
  `A.parameter_neck` (so past every start of the source-identification rays, by `source_neck_le`, `:329`) and past
  the slice necks.
- **Right inverse:** `inverse_eq`, `inverse_norm` and `inverse_range` (`:284–290`).
- **Zero:** `correction_mem`, `correction_region` and `correction_range` (`:293–297`); `equation_zero` (`:298`) at
  `originalPacket`/`originalOffset`; `correction_norm` (`:301`) with K = `A.error_constant` and A's own rate;
  `unique_in_range` (`:303`).
- **Continuity:** `continuous_carried` (`:309`).

**(a) Made once.** `Existence.lean:213–320` takes M and N′ from the premise and one Newton constant and radius per
member. Finiteness then gives one ρ (half the minimum, below ρE) and one N, taken from the `eventually_atTop`
filter. Q and x are chosen once by `choose` (`:260`, `:282`) and frozen into one structure term. The zero is found
in the larger ball of radius `rn b`, is unique there, and lies in the ρ-ball by the bound
2MKe^{−rate·ℓ} ≤ ρ (`:305–313`).

**(b) The right inverse.** `inverse_range : range = slice` is stronger than "range in the slice". Range = slice
together with D∘Q = id forces D to be injective on the slice. So Q is the inverse of the isomorphism, and it is
the only right inverse with range in the slice. Both facts are compiled in the referee's check
(`injOn_of_range_eq`, `family_rightInverse_unique`, `Check.lean:56`, `:279`).

**(c) Continuity "near a".** The gauge neighbourhood is open in `Ici S.neck` and contains a
(`isOpen_neighborhood`, `base_mem`, `TrineSpatialGluingGaugeFamilyContinuous.lean:36–38`). The field gives
continuity on {ℓ in that neighbourhood, ℓ ≥ N}, which is a relative neighbourhood of a in the ray [N, ∞).
Continuity in fact holds on the whole neighbourhood: `continuousOn_ambientZero` (`Continuity.lean:551`) is moved
into a's frame by `inverseAmbient` (`:561–592`). At a = N the neighbourhood is one-sided. That is the only
possible reading, since the zeros exist only for ℓ ≥ N, and it matches the "relative neighbourhood J of a in the
ray [N, ∞)" of the equation-continuity record.

**(d) Is this the object consult 024 describes?** Yes. Consult 024, Q3, asks for "a separately named coherent
family over the same … original data, weight, broken-pair representatives and full carrier", with common
constants and threshold, slice inverses, Newton zeros and neck continuity. For S it adds "newly selected coherent
packets" and "do not inherit an earlier family's native_recovery field".

- C is a new structure parameterised by A. Of A's corrections it uses only `tube_data`, `offset`, `offset_eq` and
  `offset_norm` (grep: no `inverse_bound`, `eventual_inverse`, old `correction`/`right_inverse`,
  `native_recovery` or `exists_weakCorrections` in the lane).
- Its inverses and zeros are new, and it does not inhabit `TrineHeightGluingCorrectionData`, which carries the old
  inverse bound.
- The handoff note (§1) explicitly expects C's zero to carry "the original TrineGluingNonlinearTubeData packet Z"
  and "its original offset". Using A's tube packet and offset is the "original completed offset section … with
  its original offset", not a new choice.
- So the assumption "C is not the finite family A … native_recovery is not inherited" holds, and the proposed
  addition A1 clarifies it correctly.

### B. The premise (`Interfaces.lean:156–239`)

`UniformSliceIsomorphism` (`:156`) is the recorded statement on the same slices: the common kernel of the two
functionals of `Csl.independent`, of codimension 2 (checked, `Check.lean:132`). The derivative is the same object:

- `centreDerivative` is the Fréchet derivative at 0 of `offsetSection`, and `offsetSection 0 = e`
  (`Check.lean:117`).
- It equals the derivative of the original packets, through `inverse_eq` and `equation_zero` of
  `TrineHeightGluingCorrectionData` (`Check.lean:109`).
- Its one reading choice is "∀ Z, every original tube packet at ℓ"; packets are not unique Lean terms.

The implications Iso → Inverse → AtOriginalPackets are sound (`sliceInverse_of_sliceIsomorphism`, `:198`, `:226`,
`:234`).

- **Equivalence at the original packets (new in the referee's check).** `atOriginalPackets_iff_iso`
  (`Check.lean:257`): the weakest premise is EQUIVALENT to the literal isomorphism statement read at A's packets.
  The converse is built with `ContinuousLinearEquiv.equivOfInverse` (`iso_of_rightInverse`, `:79`).
- **The input is necessary.** `premise_of_family` (`Check.lean:271`): the family gives the weakest premise back.

**Injectivity is part of the recorded statement.**

- An isomorphism is injective.
- "Exactly one right inverse with range in the slice" is equivalent to injectivity on the slice. If D s = 0 for
  some nonzero s in the slice, then Q + s⊗φ, with φ a nonzero functional on L⁴, is a second such inverse.
- It is load-bearing: `baseG_mem_range` (`Continuity.lean:234–240`) uses `inverse_range.symm.le` to place the
  corrected base point in range Q, as the a-posteriori estimate requires.

**Hypotheses of `exists_trineCoherentCorrectionFamily_of_originalPackets` (`Main.lean:78–88`) and their suppliers**

| Hypothesis | Supplied by |
|---|---|
| `{D δ rate}` | the selected datum S = `F.data a` |
| `[Finite carrier]` | the selector: sixth conjunct of `OriginalLocalPacket` with `prescribedHeightChordEquiv` (`Main.lean:153`) |
| `A` | the original finite family with source data (`exists_sourceData`, `gluing-smoothness--trine-spliced-source-identifications`, proved; `Nonempty` in `OriginalLocalPacket`) |
| `hδ : 0 ≤ δ` | selector, δ > 0 |
| `hrate : 0 < rate` | selector; used only for e^{−rate·ℓ} → 0 (`Existence.lean:237`) |
| `ε, hε, hπ, hH, hRound` | `F.height a`, `F.roundEnds a`; the hypotheses of `exists_finite_continuous_restoredEquation_ray` (`NativeTrineRestoredEquation.lean:515`, `gluing-smoothness--trine-equation-continuity`, proved) |
| `Csl` | `gluing-uniqueness--trine-phase-slices` (proved); exists only per member (`exists_trinePhysicalTwoPhaseSlices_on_original_family`, `NativeTrinePhysicalPhaseSlices.lean:358`), hence a parameter |
| `hInv` | `uniform-right-inverse--trine-phase-slice` (**Open**) |

**Hypotheses of `exists_trineCoherentCorrectionFamily_of_originalLocalPacket` (`Main.lean:166–172`).** ε, hε, hπ,
rate, δ, hrate, hδ : 0 < δ, F, a and hPacket come from `originalLocalPacket_selector`
(`NativeBaseStageOriginalPacket.lean:63`). A is any family of that datum. Csl and hInv are as in the table. The
cap δ < β is not used here; it enters only through the input action.

### C. Discharge

There is no input theorem, so there is nothing to discharge. What is proved is the full statement under exactly
the input's conclusion, read at A's packets, for a parameter slice family Csl. The honest record is Conditional on
that single input.

### Status

Conditional.

- **Builder** (`blueprint/build.py:470–500`): the target is in `needs`, the hypothesis text is non-empty, and the
  target is unfinished.
- **`blueprint/README.md:7`:** "a checked deduction still needs the geometric inputs linked by its conditionalOn
  arrows". This is the same convention as `cross-block-bubbles--residual-chain-index`.
- **`AGENTS.md`:** the Lean is not a narrower implication. It proves every clause, under a premise that is
  equivalent to the input at the packets used and necessary for the conclusion. Conditional does not close the
  unmet construction (uniform transversality), which keeps its own Open node.
- When the input becomes Formalized, the builder rejects a Conditional node with no unfinished input. The same
  publication must therefore compile the discharge (same Csl, original packets) and settle this node.

Accepted `conditionalOn` text (M1):

> One bound M > 0 and one neck N′, common to the complete finite carrier, such that for every member b and every
> ℓ ≥ N′ past the original neck, the derivative at the centre of the original completed offset section of the
> splice of b at ℓ, read through the original packet of the original finite family, restricted to the two-phase
> slice at ℓ of the same selected slices of gluing-uniqueness--trine-phase-slices that C uses, is an isomorphism
> onto the L⁴ target whose inverse has norm at most M (equivalently: it has a right inverse with range in that
> slice and norm at most M, and it is injective on that slice).

### D. The two analytic lemmas (`Newton.lean`)

**`norm_sub_le_of_sliceZero` (`:32`) is correct.** x is the Picard fixed point, and Tz − z = −Q f z for
z ∈ range Q. The ½-contraction (`norm_picardMap_sub_le`) gives ‖x−z‖ ≤ ½‖x−z‖ + B‖f z‖.

**`continuousAt_symm_sliceZero` (`:65`) is correct.**

- w₀ = g₀⁻¹x₀ lies in ker Λ₀; σ is a right inverse of Λ₀ (finite-dimensional, so continuous).
- A_p = Λ_p σ → 1, so A_p is eventually a unit and its inverse is continuous.
- w_p = w₀ − σ A_p⁻¹ Λ_p w₀ lies in ker Λ_p and tends to w₀.
- ‖g_p w_p‖ = ‖reader_p w_p‖ is eventually below r, because ‖x₀‖ < r strictly.
- f_p(g_p w_p) → 0 by joint continuity at (p₀, w₀).
- The estimate ‖g_p⁻¹x_p − w₀‖ ≤ K·2B‖f_p(g_p w_p)‖ + ‖w_p − w₀‖ then gives continuity.

Where each hypothesis is met in `Continuity.lean`:

- **Pulled-back slice functionals:** `Csl.left_dual_continuous` / `right_dual_continuous` at t₀, which needs
  `(Csl b).neck ≤ t₀` from `slice_neck_le`, composed with `baseNb` (`:200–205`).
- **Surjectivity:** `Csl.independent` with `surjective_prod_of_linearIndependent` (`:56`, `:242–259`); the proof
  is correct.
- **hrange / hslice:** `inverse_range` (`:219–240`).
- **Joint continuity of the section on the fixed source:** `LocalEquationContinuity` (`ContinuousOn` on
  J × closedBall ρE for every choice of packets and offsets), instantiated with A's packets and offsets on
  ℓ ≥ A.neck and with any packet plus `exists_originalOffset_of_packet` below it (`:342–386`, `:437–464`). The
  base zero is in the open ρE-ball because ρ < ρE and g_{t₀,t₀} = id (`sourceEquiv_base`, `:312–322`,
  `:426–434`).
- **Bound on the inverse identifications:** ‖g_p⁻¹‖ ≤ ‖inverseAmbient p‖ (`sourceEquiv_inverseAmbient`,
  `:160–175`), and `continuous_ambient.2` gives eventually ≤ ‖inverseAmbient p₀‖ + 1 (`:481–488`).
- **Reader:** `continuous_sourceEquiv_reader` (`:136–147`).
- **Newton constants:** B = `P.bound` from the premise; C and r are the per-member `newtonConstant` /
  `newtonRadius`, uniform in ℓ and packet (`exists_trineGluing_uniform_newtonBounds`, whose constant is the
  coefficient bound `whole_data.bound`, not an inverse bound).

There is no circularity, and nothing uses the old inverse bound or the old corrections. No continuity in ℓ of
Q_ℓ, D_ℓ or the slices is used. The final theorems have only the three standard axioms, so no `sorryAx` occurs in
the dependency closure. That includes `exists_unique_zero_in_slice`, whose file sits under the Open
`strip-gluing` node.

### E. Manuscript (`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`)

The manuscript invokes gluing; it does not carry it out. The relevant passages:

- 785–792: the boundary of the 1-dimensional moduli gives D²; "its ends are broken strips … gluing multiplies
  their weights".
- 875–878 and 1239–1247: compactified 1-dimensional spaces with only broken-strip boundary points.
- 1361–1363: "Breaking and gluing therefore give chain maps".
- 2816–2848: the phase construction, a phase-zero slice "depending continuously on the map".

There is no explicit preglue, right inverse, Newton correction or collar. The blueprint binds this action to
MS §10.5, Prop. 10.5.1 and Oh §15.5.2, Thm 15.5.2 (`math-references.json`); the referee did not open those PDFs.

C is the object these arguments need: for each broken pair, a one-parameter family of Newton zeros in the range
of a uniform slice inverse, continuous in the neck length. The collar or end argument behind "ends are broken
strips" needs the gluing map on a late ray to be continuous, injective and locally onto. This action supplies the
continuity in the fixed source coordinates. Continuity of the physical maps, injectivity and local fullness are
separate actions, as consult 024 prescribes.

### F. Two consumers

**`strip-gluing--trine-coherent-physical-equation`.** C's zero, with A's original packet and offset, is a
`TrineRegionalZeroData`. So `weak_equation` applies to exactly that state, and the recorded quantifiers (same C,
every b, every ℓ ≥ N, the tube's full value at x_{b,ℓ}) are provided. Compiled: `Check.lean:305` and `:310`, the
latter showing the tube, offset and correction are C's by `rfl`.

**`gluing-uniqueness--trine-injectivity`.** It needs x_{b,ℓ} for ℓ past C's threshold and the phase normalisation
of the same slices.

- `family_phases_vanish` (`Check.lean:319`): for every b and ℓ ≥ C.neck, both physical phases of `(Csl b)` vanish
  at the shifted maps of the selected zero (from `pullback_left`/`pullback_right` together with range = slice).
- The calibration ν = ℓ and the recoveries remain that consumer's work and the work of its other inputs.
- The proposed addition A2 (the same Csl) is essential here.

### G. Compiled check

File: `research/agents/trine_coherent_corrections/referee/Check.lean`. It imports `Audit` and `Regional`. It
contains:

- abstract lemmas (`:56`, `:67`, `:79`);
- faithfulness examples for the abbreviations (`:109–146`);
- `referee_closing_flat` (`:153`), with every hypothesis explicit, the premise written out at
  `(A.corrections b ℓ h).tube_data`, and the conclusion flat: every clause of the record without the structure;
- `referee_selected` (`:213`) and the slice-existence / ∃Csl packaging (`:224`);
- `atOriginalPackets_iff_iso`, `premise_of_family`, `family_rightInverse_unique` and the premise-form
  implications (`:257–293`);
- the consumer checks and a `toRegionalFamily` example (`:305–343`);
- 13 enforced `#guard_msgs` axiom checks: the referee's six theorems; `_of_originalPackets`,
  `exists_trineCoherentCorrectionFamily`, `_of_isomorphism`, `_of_originalLocalPacket`,
  `exists_slices_…_of_originalLocalPacket`, `continuousAt_symm_sliceZero` and `toRegionalFamily`. All show
  [propext, Classical.choice, Quot.sound].

Receipt line (`leanq-receipts.jsonl`): time 2026-12-06T16:15:13+0100, mode check, agent tccref, exit_code 0,
elapsed 21.0 s, command `lean -j 1 -M8192 -DwarningAsError=true`, source_sha256
`6047ad1f7599ab2d41a2edbfc0229de26ef713bbd3238d9e86e49a7230f733df`, toolchain leanprover/lean4:v4.36.0,
dependency artifacts `Audit` (olean e86d7632…) and `Regional` (olean 191a3649…), missing_dependency_artifacts [].

### H. The proposed record, sentence by sentence

- **E1 — L.** Accurate. Optionally add "(equivalent to the recorded isomorphism statement read at those packets:
  referee check atOriginalPackets_iff_iso)".
- **E2 — L.** Accurate. "One field for every clause" is slightly loose: the packet and offset are definitions, not
  fields. Optionally replace "continuous on the gauge neighbourhood of a (restricted to ℓ ≥ neck)" by "continuous
  on the gauge neighbourhood of a, an open neighbourhood of a in the source ray, restricted to ℓ ≥ neck".
- **E3 — L.** Accurate (grep-verified). Write "The tube packets and offsets are …".
- **E4 — L.** Accurate. Note that the first two forms quantify over every original tube packet. Add: "the weakest
  form is equivalent to the isomorphism statement read at the original packets of A, and it is also implied by
  the family itself (referee checks)".
- **E5 — accurate.**
- **E6 — L.** As written it says 0 < rate is a hypothesis of an applied theorem, which it is not, and it omits ε
  and Csl. Replacement: "The other hypotheses of the general theorem are the finiteness of the carrier, 0 ≤ δ, and
  ε with 0 < ε < π, the height Hamiltonian and the round ends (the hypotheses of
  exists_finite_continuous_restoredEquation_ray of gluing-smoothness--trine-equation-continuity), 0 < rate (for
  the decay e^{−rate·ℓ} → 0 that fixes the common neck) and the slices Csl of
  gluing-uniqueness--trine-phase-slices; at the selected datum all but Csl and the premise come from the selector
  (E5)."
- **E7 — L.** Accurate. Optionally name the Newton bounds `exists_trineGluing_uniform_newtonBounds`
  (`TrineHeightGluingNonlinearNewton.lean`). Also add the readers `continuous_sourceEquiv_reader`,
  `continuous_ambient` and `sourceEquiv_inverseAmbient` of
  `gluing-smoothness--trine-spliced-source-identifications` (the bound on g⁻¹), `exists_originalOffset_of_packet`,
  and the fact that the injectivity clause (range = slice) is used.
- **E8 — L.** Clarify: "(if the input is proved for some slices, exists_slices_trineCoherentCorrectionFamily gives
  the family for those same slices)".
- **E9 — M2.** Replacement: "Nine new additive modules (the seven of the family and the regional adapter
  Regional.lean with RegionalAudit.lean), strict local builds with receipts, 70 enforced three-axiom guards (61 in
  Audit.lean, 9 in RegionalAudit.lean); independent statement referee with its own compiled check
  (evidence/trine-coherent-corrections-referee.md)." Also add `files` += `Regional.lean` and `RegionalAudit.lean`.
- **E10 — L.** Suggested: "… this action can be recorded Formalized in the same publication, after a compiled
  discharge of the premise for the same Csl at the original packets (the builder rejects a Conditional node
  without an unfinished input)."
- **E11 — accurate.**
- **A1 — L.** "the original tube packets, offsets, branches …". Otherwise accurate.
- **A2 — accurate and essential.**
- **conditionalOn — M1**, exact text given under "Status" above.

Answers to the two questions of the proposal:

- **Status:** Conditional.
- **Direct arrows:** none required. Consult 024's arrow rule fixed the inputs and its referee accepted them; both
  used proved actions are ancestors. Optionally (L) add `gluing-uniqueness--trine-phase-slices`, since the
  continuity proof uses the slice fields directly.

One more L: the `math-references.json` note for this node, "Open: one coherent …", would become stale. Replace it
with "Checked implication: one coherent (neck-continuous) local-S correction family under the uniform slice
inverse; that input remains open (consult 024, Q3)."

### I. Hygiene

- No `sorry`, `axiom`, `native_decide`, `unsafe` or `admit` in the nine files. `RegionalAudit.lean:8` only
  contains the word "axiom" in its doc comment.
- `import all` appears only at `Existence.lean:6`, to unfold `spatialOffsetSection` for the identity
  remainder(offset section) = remainder(section).
- No tracked file is modified; all lane files are untracked additions.
- `check_receipts.py`: 9 modules, all match. For each of the 7 reviewed modules the referee also verified that
  the receipt's source hash equals the current file, the dependency artifact hashes are unchanged, the published
  artifacts match, and the builds are strict (`-DwarningAsError=true`, exit 0).
- `Audit.lean` enforces 61 `#guard_msgs` covering every theorem of the seven modules; definitions and structures
  are not guarded individually but sit inside the guarded closures.
- The referee's own git commands were read-only.

### J. Addendum: the regional adapter (`Regional.lean`, `RegionalAudit.lean`)

1. **Faithful to the handoff note (§§1, 3).** `regionalZero` copies exactly the six fields from C:
   `originalPacket`, `originalOffset`, `offset_isOriginal`, `C.correction`, `correction_region`, `equation_zero`.
   `regionalBranch` keeps A's left, right, splice and inverse. `toRegionalFamily` has neck `C.neck`, envelope
   (2·C.bound·A.error_constant)·e^{−rate·ℓ} (via `trineRegional_exponential_bound_tendsto_zero`) and `norm_le` =
   `C.correction_norm`. There is no Newton call and no choice; the `rfl` lemmas confirm it, and the referee's
   example at `Check.lean:331` does too.
2. **Extra hypotheses.** 0 < rate is the only one for `toRegionalFamily`; `regionalZero` needs none.
   `toRegionalFamily_recoveredStrip_map` also takes 0 < δ, which is the recovery's own requirement.
3. **Receipts.** Strict build receipts at 16:09:26 and 16:09:55, exit 0, hashes current. `RegionalAudit` has 9
   guards covering all 9 theorems of `Regional.lean`.
4. **E12 — L.** "Proved all-packet results" could be read as Formalized actions. Suggest "… into the
   regional-zero interface of the accepted regional-zero results (evidence/native-trine-regional-referee.md) …";
   the rest is accurate.

### Corrections applied in the published record

- **M1:** the `conditionalOn` hypothesis is the referee's text, verbatim.
- **M2:** the evidence names nine modules and 70 guards, and `files` lists `Regional.lean` and
  `RegionalAudit.lean`.
- **L (E1–E4, E6–E8, E10, E12, A1):** the suggested wordings and additions are applied.
- **L (reference note):** the note in `math-references.json` is replaced by the suggested text.
- **L (optional direct arrow from `gluing-uniqueness--trine-phase-slices`):** not applied. The action keeps its
  five arrows, so the frozen layout is reused unchanged; the slices remain an ancestor through two inputs.
