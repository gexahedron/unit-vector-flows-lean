module

public import JainFirst.Unconditional.ContinuationChordMatching.Neck
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome

/-!
# Completion of the selected levels at their chord ends

Blueprint action `continuation-maps--level-chord-matching`, lane `continuation_chord_matching`.

The outcome of `continuation-maps--central-removable-singularities` for one selected level
(`NativePunctureRemovalOutcome`: the filled map on the whole closed strip, its equation `∂ₜ − X = J∂ₛ`, its
traces indexed by `s`, its compact carrier and its integrable density) is read in the form of the chord-end
theorem of `continuation-maps--central-level-chord-ends` (intrinsic equation `ContinuationEquationAt`, tracks on
the closed strip, compact image closure, integrable `continuationRawDensity` on the open strip). This is the
short adapter owed by every consumer of the chord-end theorem (first compiled by its referee); it is part of this
lane.

* `complete_central_level`: with the chord-end statement `LimitLevelsComplete` of the continuation datum, the
  filled central level is the strip map of a native `ContinuationStrip` between complete chords of the two end
  data.
* `complete_escaping_level`: with the chord-end statement of an autonomous end datum, a filled escaping level
  is the strip map of a native `Strip` of that datum (`stripOfAutonomous`, the converse of
  `Strip.toContinuation`).
* `limitLevelsComplete_autonomous`: the chord-end statement of an autonomous end datum in a retained endpoint
  regime (`exists_continuationStrip_of_autonomous`).
* `tendsto_slice_of_level_central`, `tendsto_slice_of_level_escaping`: at every fixed longitudinal offset beyond
  the recorded punctures, the slices of the selected sequence at the selected centre converge to the slice of
  the completed level (from the locally uniform convergence retained by the extraction).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordMatching

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.StripCompactness
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationChordEnds JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

section Adapter

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The removal outcome's equation `∂ₜ v − X = J ∂ₛ v` is the intrinsic continuation equation. -/
theorem continuationEquationAt_of_local {D : ContinuationData form} {v : R2 → M} {z : R2}
    (h : LocalContinuationEquation D v z) : ContinuationEquationAt D v z := by
  rw [continuationEquationAt_iff]
  unfold LocalContinuationEquation at h
  rw [h, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply]
  exact add_neg_cancel _

/-- The removal outcome's density is the intrinsic continuation density. -/
theorem continuationRawDensity_eq_local (D : ContinuationData form) (v : R2 → M) (z : R2) :
    continuationRawDensity D v z = localContinuationDensity D v z := by
  rw [continuationRawDensity_eq]
  rfl

/-- The fields of a removal outcome give the hypotheses of the chord-end theorem: the intrinsic equation, the
two tracks on the closed strip, compact image closure and integrable intrinsic density. -/
theorem limitLevel_of_removalOutcome {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {Kc : Set M} {Z : Finset R2} {v w : R2 → M}
    (h : NativePunctureRemovalOutcome D (lower ∘ stripParameter) (upper ∘ stripParameter) Kc Z v w) :
    ContMDiffOn IR I ∞ w closedStrip ∧
      (∀ z ∈ openStrip, ContinuationEquationAt D w z) ∧
      (∀ z ∈ closedStrip, z.2 = 0 → w z ∈ lower (stripParameter z.1)) ∧
      (∀ z ∈ closedStrip, z.2 = 1 → w z ∈ upper (stripParameter z.1)) ∧
      IsCompact (closure (w '' closedStrip)) ∧
      IntegrableOn (continuationRawDensity D w) openStrip := by
  have hopen : IsOpen (openStrip : Set R2) := isOpen_Ioo.preimage continuous_snd
  have hsub : (openStrip : Set R2) ⊆ closedStrip := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  refine ⟨h.smooth, fun z hz ↦ continuationEquationAt_of_local (h.equation z hz), ?_, ?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ _ (rfl : t = 0)
    exact h.lower_trace s
  · rintro ⟨s, t⟩ _ (rfl : t = 1)
    exact h.upper_trace s
  · exact h.target_compact.of_isClosed_subset isClosed_closure
      (closure_minimal h.confined.image_subset h.target_compact.isClosed)
  · exact (h.finite_energy.mono_set hsub).congr_fun
      (fun z _ ↦ (continuationRawDensity_eq_local D w z).symm) hopen.measurableSet

/-- An autonomous level returned in the `ofStripData` form is a native `Strip` of the end datum (the converse
of `Strip.toContinuation`). -/
def stripOfAutonomous [FiniteDimensional ℝ E] [I.Boundaryless] {A : StripData form} {L₀ L₁ : Set M}
    {x y : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (ContinuationData.ofStripData A) (fun _ ↦ L₀) (fun _ ↦ L₁)
      x.val y.val) : Strip A x y where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation z hz :=
    (residual_eq_zero_iff_intrinsic A u.map z).2
      (stripEquationAt_of_exactOnStripData (ofStripData_exactOnStripData A univ) (mem_univ _)
        ((continuationEquationAt_iff _ _ z).2 (u.equation z hz)))
  finiteEnergy := by
    have hopen : IsOpen (openStrip : Set R2) := isOpen_Ioo.preimage continuous_snd
    refine u.finiteEnergy.congr_fun (fun z _ ↦ ?_) hopen.measurableSet
    rw [continuationDensity_eq_continuationRawDensity,
      density_of_exactOnStripData (ofStripData_exactOnStripData A univ) _ (mem_univ _),
      ← stripDensity_eq_stripRawDensity]

theorem stripOfAutonomous_map [FiniteDimensional ℝ E] [I.Boundaryless] {A : StripData form} {L₀ L₁ : Set M}
    {x y : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (ContinuationData.ofStripData A) (fun _ ↦ L₀) (fun _ ↦ L₁)
      x.val y.val) : (stripOfAutonomous u).map = u.map := rfl

end Adapter

section Complete

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M}

/-- **Completion of the central level.** Given the chord-end statement `LimitLevelsComplete` of the
continuation datum `D` (action `continuation-maps--central-level-chord-ends`), the filled central level `w`
(removal outcome of the selected central limit `v`) is the strip map of a native
`ContinuationStrip D lower upper xPos xNeg` between complete chords of the two end data. -/
theorem complete_central_level {ANeg APos : StripData form} {L0N L1N L0P L1P : Set M}
    (hLLC : LimitLevelsComplete D lower upper ANeg APos L0N L1N L0P L1P)
    {Kc : Set M} {Z : Finset R2} {v w : R2 → M}
    (hout : NativePunctureRemovalOutcome D (lower ∘ stripParameter) (upper ∘ stripParameter)
      Kc Z v w) :
    ∃ (xNeg : HamiltonianChord ANeg L0N L1N) (xPos : HamiltonianChord APos L0P L1P)
      (U : ContinuationStrip D lower upper xPos.val xNeg.val),
      ∀ z ∈ closedStrip, stripMap U.map z = w z := by
  obtain ⟨hv, hEq, hlo, hup, hcpt, hfin⟩ := limitLevel_of_removalOutcome hout
  obtain ⟨xNeg, xPos, U, -, -, hmap, -⟩ := hLLC w hv hEq hlo hup hcpt hfin
  exact ⟨xNeg, xPos, U, hmap⟩

/-- **Completion of an escaping level.** Given the chord-end statement for the autonomous end datum `P`, the
filled escaping level `w` (removal outcome of the selected autonomous limit `v`) is the strip map of a native
`Strip P xPos xNeg`. -/
theorem complete_escaping_level {P : StripData form} {L₀ L₁ : Set M}
    (hLLE : LimitLevelsComplete (ContinuationData.ofStripData P) (fun _ ↦ L₀) (fun _ ↦ L₁) P P
      L₀ L₁ L₀ L₁)
    {Kc : Set M} {Z : Finset R2} {v w : R2 → M}
    (hout : NativePunctureRemovalOutcome (ContinuationData.ofStripData P) (fun _ ↦ L₀) (fun _ ↦ L₁)
      Kc Z v w) :
    ∃ (xNeg xPos : HamiltonianChord P L₀ L₁) (U : Strip P xPos xNeg),
      ∀ z ∈ closedStrip, stripMap U.map z = w z := by
  obtain ⟨hv, hEq, hlo, hup, hcpt, hfin⟩ :=
    limitLevel_of_removalOutcome (lower := fun _ ↦ L₀) (upper := fun _ ↦ L₁) hout
  obtain ⟨xNeg, xPos, U, -, -, hmap, -⟩ := hLLE w hv hEq hlo hup hcpt hfin
  exact ⟨xNeg, xPos, stripOfAutonomous U, hmap⟩

/-- **The chord-end statement for an autonomous end datum** in a retained endpoint regime: every
finite-energy limit level of `ContinuationData.ofStripData A` with the fixed labels completes at its chord
ends (`exists_continuationStrip_of_autonomous`). -/
theorem limitLevelsComplete_autonomous (hω : form.IsSymplectic) {ι : M → Y}
    (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    {A : StripData form} {B₀ B₁ : BraneData I M}
    [B₀.model.Boundaryless] [IsManifold B₀.model ∞ B₀.carrier]
    [B₁.model.Boundaryless] [IsManifold B₁.model ∞ B₁.carrier]
    (hreg : EndpointRegime hω A B₀ B₁) (hc₀ : IsClosed B₀.support) (hc₁ : IsClosed B₁.support)
    {L₀ L₁ : Set M} (h₀ : B₀.support = L₀) (h₁ : B₁.support = L₁) :
    LimitLevelsComplete (ContinuationData.ofStripData A) (fun _ ↦ L₀) (fun _ ↦ L₁) A A
      L₀ L₁ L₀ L₁ := by
  subst h₀ h₁
  intro v hv hEq hlo hup hcpt hfin
  exact exists_continuationStrip_of_autonomous hω hι hιe hreg hc₀ hc₁ hv hEq hlo hup hcpt hfin

end Complete

section Convergence

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- A finite set of the plane has bounded longitudinal coordinates. -/
theorem exists_abs_fst_lt (Z : Finset R2) : ∃ R : ℝ, ∀ q ∈ Z, |q.1| < R := by
  obtain ⟨R, hR⟩ := (Z.finite_toSet.image fun q : R2 ↦ |q.1|).bddAbove
  exact ⟨R + 1, fun q hq ↦ (hR ⟨q, hq, rfl⟩).trans_lt (lt_add_one R)⟩

theorem segment_subset_of_abs {Z : Finset R2} {R s : ℝ} (hR : ∀ q ∈ Z, |q.1| < R) (hs : R ≤ |s|) :
    {s} ×ˢ Icc (0 : ℝ) 1 ⊆ closedStrip \ (Z : Set R2) := by
  rintro ⟨s', t⟩ ⟨rfl, ht⟩
  refine ⟨ht, fun hq ↦ ?_⟩
  exact (not_lt_of_ge hs) (hR _ hq)

/-- **Slices of the central level.** At every fixed `s` beyond the recorded punctures, the slices of the
selected sequence converge to the slice of any continuation strip whose map agrees with the central limit off
the punctures. -/
theorem tendsto_slice_of_level_central {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {Zc : Finset ℂ} {vc : R2 → M}
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (σ n)).map) vc atTop
      (closedStrip ∩ (physicalPunctures Zc : Set R2)ᶜ))
    {D' : ContinuationData form} {lower' upper' : ChordInterval → Set M} {i' o' : C(ChordInterval, M)}
    (U : ContinuationStrip D' lower' upper' i' o')
    (hU : ∀ z ∈ closedStrip \ (physicalPunctures Zc : Set R2), stripMap U.map z = vc z) :
    ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      Tendsto (fun n ↦ slice (u (σ n)) (0 + s)) atTop (𝓝 (slice U s)) := by
  obtain ⟨R, hR⟩ := exists_abs_fst_lt (physicalPunctures Zc)
  refine ⟨R, fun s hs ↦ ?_⟩
  have hseg := segment_subset_of_abs hR hs
  have hunif : TendstoUniformlyOn (fun n ↦ stripMap (u (σ n)).map) vc atTop
      ({s} ×ˢ Icc (0 : ℝ) 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_singleton.prod isCompact_Icc)).1
      (hval.mono fun q hq ↦ ⟨(hseg hq).1, (hseg hq).2⟩)
  refine tendsto_of_tendstoUniformlyOn_segment hunif (fun n t ↦ ?_) (fun t ↦ ?_)
  · rw [slice_apply_eq_stripMap, zero_add]
  · rw [slice_apply_eq_stripMap]
    exact hU _ (hseg ⟨rfl, t.2⟩)

/-- **Slices of an escaping level.** At every fixed `s` beyond the recorded punctures, the slices of the
selected sequence at the selected centre converge to the slice of any continuation strip whose map agrees with
the escaping limit off the punctures. -/
theorem tendsto_slice_of_level_escaping {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {c : ℕ → ℝ} {P : StripData form} {L₀ L₁ K : Set M} {Z : Finset R2} {v : ℂ → M}
    (hlim : NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u (σ n)) (c n)) Z v)
    {D' : ContinuationData form} {lower' upper' : ChordInterval → Set M} {i' o' : C(ChordInterval, M)}
    (U : ContinuationStrip D' lower' upper' i' o')
    (hU : ∀ z ∈ closedStrip \ (Z : Set R2), stripMap U.map z = realRead v z) :
    ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      Tendsto (fun n ↦ slice (u (σ n)) (c n + s)) atTop (𝓝 (slice U s)) := by
  obtain ⟨-, hval, -⟩ := native_escaping_real_readout (fun n ↦ u (σ n)) c hlim
  obtain ⟨R, hR⟩ := exists_abs_fst_lt Z
  refine ⟨R, fun s hs ↦ ?_⟩
  have hseg := segment_subset_of_abs hR hs
  have hunif : TendstoUniformlyOn (fun n ↦ stripMap (compactStripShift (c n) (u (σ n)).map))
      (v ∘ Complex.equivRealProdCLM.symm) atTop ({s} ×ˢ Icc (0 : ℝ) 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_singleton.prod isCompact_Icc)).1 (hval.mono hseg)
  refine tendsto_of_tendstoUniformlyOn_segment hunif (fun n t ↦ ?_) (fun t ↦ ?_)
  · rw [slice_apply_eq_stripMap, stripMap_compactStripShift, add_comm]
  · rw [slice_apply_eq_stripMap]
    exact hU _ (hseg ⟨rfl, t.2⟩)

end Convergence

end JainFirst.Unconditional.ContinuationChordMatching
