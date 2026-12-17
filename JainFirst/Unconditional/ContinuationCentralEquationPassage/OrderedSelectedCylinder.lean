module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedChargedEndpointData
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingHorizontalReadback
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailWidthHook
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedBoundedCylinder
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedTailGap
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedOrderedEnergyBudget
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingSelectedGradient
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import all JainFirst.StripCompactnessRescaling

/-! Ordered bounded-energy levels for the actual retained cylindrical
continuation. One uniform positive escaping-centre charge is chosen before
the sequence or its exterior chords and budget. All limits and integrals
refer to the same retained member and common subsequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

section Result

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The exact zero-shift central level, the charged signed autonomous levels,
their full original energy budget and residual mass all use S.subsequence.
The order and diverging gaps of `S` include the distinguished exact zero. -/
def OrderedNativeSelectedContinuationLevels
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) (δc δe B χ : ℝ) : Prop :=
  ∃ (N : ℕ) (F : ContinuationCentreFamily
      (NativeChargedEscapingProfile ends left right target u δe B χ) N)
    (S : OrderedCentreRefinement F) (Zc : Finset ℂ) (vc : R2 → M),
    (N : ℝ) * χ ≤ B ∧
    OrderedCentralLevelOn u S.subsequence δc B Zc vc ∧
    OrderedNativeLevelEnergyBudget ends left right target u S δe B χ vc ∧
    ∀ W : Set R2, IsCompact W → W ⊆ closedStrip →
      ∀ a : ℕ → ℝ, (∀ i, Tendsto (fun n ↦ |a n - S.centre i n|) atTop atTop) →
        Tendsto (fun n ↦ continuationNativeWindowMass u W (S.subsequence n) (a n)) atTop (𝓝 0)

/-- Attach the whole original budget to the already ordered central and
escaping family. In particular this introduces no further subsequence. -/
theorem ordered_native_selected_levels (hf : form.IsNondegenerate)
    [FiniteDimensional ℝ E] [I.Boundaryless]
    (ends : Bool → StripData form) (left right target : Bool → Set M)
    (u : ℕ → ContinuationStrip D lower upper input output) {δc δe B χ : ℝ}
    (hχ : 0 < χ) (hB : ∀ n, (u n).energy ≤ B)
    (hCentral : ∀ (σ : ℕ → ℕ), StrictMono σ →
      BoundedCentralContinuationLevel (u ∘ σ) δc B)
    (hRealize : RealizeAnyNativeWindow u
      (NativeChargedEscapingProfile ends left right target u δe B χ)) :
    OrderedNativeSelectedContinuationLevels ends left right target u δc δe B χ := by
  obtain ⟨N,F,S,Z,vc,hCount,hC,hProfiles,hRes⟩ :=
    ordered_continuation_core u hχ hB hCentral NativeChargedEscapingProfile.keep
      NativeChargedEscapingProfile.charge hRealize
  exact ⟨N,F,S,Z,vc,hCount,hC,
    selected_ordered_native_energy_budget hf ends left right target u S hC hProfiles hB,hRes⟩

variable {P : StripData form} {v : ℂ → M}

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "ρ" => continuationLimitDensity (ContinuationData.ofStripData P)
  (EquationPassage.realRead v)

/-- Exact smooth closed-strip data imply finiteness of every transverse
slice, not merely almost every one from the whole-strip energy theorem.
Use the continuous within area on the closed strip and its exact equality
with the ordinary native density away from the two null endpoints. -/
theorem native_zeroHamiltonian_transverse_energy_integrable
    (hH : ∀ t x, P.hamiltonian (t,x) = 0)
    (hv : ContMDiffOn Iℂ I ∞ v complexStrip) (s : ℝ) :
    IntegrableOn (fun t ↦ ρ (s,t)) (Icc (0 : ℝ) 1) := by
  let L' := Complex.equivRealProdCLM.symm
  let A := boundaryAreaDensity form v complexStrip
  let f : ℝ → ℂ := fun t ↦ L' (s,t)
  have hc : ContinuousOn (A ∘ f) (Icc (0 : ℝ) 1) :=
    (CrossBlock.continuousOn_boundaryAreaDensity_of_contMDiffOn Extraction.uniqueDiffOn_complexStrip
      (hv.of_le (by simp)) form).comp
      (L'.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun _ ht ↦ ht)
  refine (hc.integrableOn_compact isCompact_Icc).congr ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  exact (zeroHamiltonian_limit_density_eq_area hH hv ht).symm

/-- Turn the original interior vertical derivative coercivity into the
slice inequality used by the selected cylindrical realization. -/
theorem native_zeroHamiltonian_slice_coercivity_of_vertical_bound
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {e : M → Y}
    (he : Isometry e) (hSmooth : ContMDiff I 𝓘(ℝ, Y) 1 e)
    (hH : ∀ t x, P.hamiltonian (t,x) = 0) (hv : ContMDiffOn Iℂ I ∞ v complexStrip)
    {C : ℝ} (hC : 0 < C)
    (hVertical : ∀ s : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (e ∘ EquationPassage.realRead v) Floer.closedStrip (s,t) (0,1)‖ ^ 2 ≤
        C * ρ (s,t)) :
    NativeLimitTransverseSliceCoercivity P v := by
  have hL : ContMDiff IR Iℂ ∞ Complex.equivRealProdCLM.symm :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff
  have hvR : ContMDiffOn IR I ∞ (EquationPassage.realRead v) Floer.closedStrip :=
    hv.comp hL.contMDiffOn (fun _ hz ↦ hz)
  have hf : ContDiffOn ℝ 1 (e ∘ EquationPassage.realRead v) Floer.closedStrip :=
    contMDiffOn_iff_contDiffOn.1 (hSmooth.comp_contMDiffOn (hvR.of_le (by simp)))
  exact ⟨0,C,hC,fun s _ ↦ slice_width_le_transverse_density he hf
    (native_zeroHamiltonian_transverse_energy_integrable hH hv s) (hVertical s)⟩

end Result

section Cylinder
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

/-- Order all exact retained cylindrical levels once the vertical estimate
for the actual autonomous limit is available. The horizontal estimate is
from the same sequence's original continuation maps, not an extra premise. -/
theorem retained_cylindrical_ordered_levels_of_vertical
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s)
    (hVertical : ∀ positive : Bool,
      NativeLimitTailAnalysis Aret (Lret (if positive then chordFinish else chordStart))
        Uret Bret (NativeLimitTransverseSliceCoercivity Aret)) :
    ∃ (δc δe χ : ℝ), 0 < δc ∧ 0 < δe ∧ 0 < χ ∧
      ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
        {o : HamiltonianChord Aret (Lret chordStart) Uret}
        (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
        {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        OrderedNativeSelectedContinuationLevels (fun _ ↦ Aret)
          (fun positive ↦ Lret (if positive then chordFinish else chordStart))
          (fun _ ↦ Uret) (fun _ ↦ Bret) u δc δe B χ := by
  obtain ⟨δc,hδc,hCentral⟩ := selected_cylindrical_bounded_central_level
    G φ edge hRef upper hUpper hR WB s a Aret forward K c
  obtain ⟨δe,hδe,hExtract⟩ :=
    retained_cylindrical_native_signed_endpoint_extraction G φ edge hQ W s p b forward K c
  obtain ⟨η,hη,hGap⟩ :=
    retained_cylindrical_signed_tail_energy_gap G φ edge hQ W s p b forward K
      (retained_both_ends_tail_energy_gap hQ W s p b he)
  obtain ⟨δg,hδg,C,hC,hEstimate⟩ := selected_cylindrical_continuation_gradient
    G φ edge hRef upper hUpper hR WB s a Aret forward K c
  let χ := min δe (η / 2)
  have hχ : 0 < χ := lt_min hδe (half_pos hη)
  have hχδ : χ ≤ δe := min_le_left _ _
  have hχη : χ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  refine ⟨δc,δe,χ,hδc,hδe,hχ,?_⟩
  intro i o u B hB
  let hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  have heIso := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heSmooth := e.contMDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hKeepCentral (σ : ℕ → ℕ) (_hσ : StrictMono σ) :
      BoundedCentralContinuationLevel (u ∘ σ) δc B :=
    hCentral (u ∘ σ) (fun n ↦ hB (σ n))
  have hHor (positive : Bool) :
      NativeLimitTailSequenceAnalysis Aret (Lret (if positive then chordFinish else chordStart))
        Uret Bret u NativeLimitHorizontalTail := by
    intro σ shift v _hσ hExact hLim hInt
    have hQEq (q : R2) (hq : q ∈ Floer.openStrip) : EquationPassage.FloerEquationAt Aret v q :=
      hLim.2.2.2.2.2.1 q hq (by simp)
    obtain ⟨R',B',hB',hLip⟩ := escaping_horizontal_bound_of_original_small_energy hf heIso
      heSmooth hδg hC (u ∘ σ) shift
      (fun n _ _ hz hr hr4 hE ↦ hEstimate (u (σ n)) hz hr hr4 hE)
      hLim hExact hInt (native_escaping_limit_density_ae_nonneg hQEq)
    exact ⟨R',B',1 / 16,hB',by norm_num,hLip⟩
  have hRealize (positive : Bool) : NativeUnpuncturedTailSequenceRealization Aret
      (Lret (if positive then chordFinish else chordStart)) Uret Bret u :=
    retained_cylindrical_unpunctured_tail_sequence_hook hQ W s p b K he positive c u
      (hHor positive) (hVertical positive)
  refine ordered_native_selected_levels hf (fun _ ↦ Aret)
    (fun positive ↦ Lret (if positive then chordFinish else chordStart))
    (fun _ ↦ Uret) (fun _ ↦ Bret) u hχ hB hKeepCentral ?_
  intro W' hW' hWS σ hσ shift hEsc d hd hLim
  exact exists_native_charged_escaping_profile_refinement_from_sequence hf u hχδ hB
    (hExtract hδe le_rfl u hB) selectedContinuationEndpointCut
    (retained_cylindrical_signed_collar G φ edge hQ W s p b forward K c)
    hRealize (fun positive i o w hw ↦ hχη.trans_le (hGap positive i o w hw))
    hW' hWS σ hσ shift hEsc d hd hLim

/-- The selected cylindrical case of the paper's ordered-level theorem.
The same native smooth map controls the vertical estimate for both literal
end labels. Nothing beyond the retained geometry and fixed selected member
is required before the uniform thresholds are chosen. -/
theorem retained_cylindrical_ordered_levels
    (K : CylFamily) (c : HilbertParameters) (he : edge ∉ s) :
    ∃ (δc δe χ : ℝ), 0 < δc ∧ 0 < δe ∧ 0 < χ ∧
      ∀ {i : HamiltonianChord Aret (Lret chordFinish) Uret}
        {o : HamiltonianChord Aret (Lret chordStart) Uret}
        (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
        {B : ℝ}, (∀ n, (u n).energy ≤ B) →
        OrderedNativeSelectedContinuationLevels (fun _ ↦ Aret)
          (fun positive ↦ Lret (if positive then chordFinish else chordStart))
          (fun _ ↦ Uret) (fun _ ↦ Bret) u δc δe B χ := by
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  have heIso := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heSmooth := e.contMDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hZero := retainedData_hamiltonian_zero hQ W s p b
  obtain ⟨C,hC,hVert⟩ := exists_compact_zeroH_vertical_density_bound Aret e.contMDiff hK hZero
  apply retained_cylindrical_ordered_levels_of_vertical hQ W s p b K c he
  intro positive v hv hvK _ _ hEq _
  let f := EquationPassage.realRead v
  have hL : ContMDiff IR Iℂ ∞ Complex.equivRealProdCLM.symm :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff
  have hvR := hv.comp hL.contMDiffOn (fun _ (hz : _ ∈ Floer.closedStrip) ↦ hz)
  have hKR : MapsTo f Floer.closedStrip Bret := fun q hq ↦ hvK hq
  have hJ (q : R2) (hq : q ∈ Floer.openStrip) :
      mfderiv IR Iret f q (0,1) =
        (Aret).complexStructure.tangentEndomorphism (q.2,f q) (mfderiv IR Iret f q (1,0)) := by
    have hh := hEq q hq
    unfold EquationPassage.FloerEquationAt at hh
    rw [show (fun x ↦ (Aret).hamiltonian (q.2,x)) = fun _ ↦ 0 from funext (hZero q.2),
      SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero] at hh
    rw [eq_neg_of_add_eq_zero_left hh,map_neg,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,neg_neg]
  exact native_zeroHamiltonian_slice_coercivity_of_vertical_bound heIso heSmooth hZero hv hC
    (fun s t ht ↦ hVert f hvR hKR hJ (s,t) ht)

end Cylinder

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_native_selected_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.ordered_native_selected_levels

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_ordered_levels_of_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_ordered_levels_of_vertical

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_transverse_energy_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_transverse_energy_integrable

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_slice_coercivity_of_vertical_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_zeroHamiltonian_slice_coercivity_of_vertical_bound

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_ordered_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.retained_cylindrical_ordered_levels
