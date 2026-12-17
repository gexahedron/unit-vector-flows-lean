module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardPhaseMoments
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardPhaseInjective

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Exact injectivity of the real-neck parameter in the native quotient
for the original phase-normalized forward corrected representatives. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4700000

local instance forwardExactInjectionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u v : C(Square,M)}
  {FL : CobordismFixedBoundaryAmbientFrame i u} {FR : CobordismFixedBoundaryAmbientFrame i v}
  (TL : CobordismFixedBoundaryCompactTube i j₀ j₁ u FL.matrix)
  (TR : CobordismFixedBoundaryCompactTube i j₀ j₁ v FR.matrix)
  {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  (SL : SpatialStripTube I (M := M) δ PL) (SR : SpatialStripTube I (M := M) δ PR)
  (hSL : SL.compactTube = TL.tube) (hSR : SR.compactTube = TR.tube)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "Planes" ℓ:max => (DirectSplice.tracePlanes ψ SL SR eL eR B ℓ)

variable {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

private theorem cylindrical_probe_support_longitudinal_bound (K : InteriorPhaseTest E) :
    ∃ R ≥ (0 : ℝ), ∀ z ∈ tsupport K.cutoff, |z.1| ≤ R := by
  obtain ⟨R,hR⟩ := (K.compact.image continuous_fst.abs).bddAbove
  exact ⟨max 0 R,le_max_left _ _,fun z hz ↦ (hR (mem_image_of_mem _ hz)).trans (le_max_right _ _)⟩

include hSL hSR in
/-- Two forward families represented by the same selected tube/phase
packets cannot identify distinct sufficient long lengths in the
original translation quotient. The two phase tests and their slopes
are obtained from the selected normalization, then the actual local
and global steps are applied. The hypotheses hPhysical are the
physical output of ForwardFamily, not a continuity or injectivity
assumption about the family. -/
theorem cylindrical_forward_exact_phase_injection
    (u₀ : Strip A middle output) (v₀ : Strip A input middle)
    (huMap : u₀.map = u) (hvMap : v₀.map = v)
    (hu : u₀.Nonstationary) (hv : v₀.Nonstationary) (hDistinct : input ≠ output)
    (KL KR : InteriorPhaseTest E)
    (hNormL : (∫ z, KL.cutoff z * KL.covector (cobordismFixedBoundary_longitudinalField u FL.frame z) ∂ν) = 1)
    (hNormR : (∫ z, KR.cutoff z * KR.covector (cobordismFixedBoundary_longitudinalField v FR.frame z) ∂ν) = 1)
    (w : ℝ → Strip A input output)
    (hPhysical : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (u₀.map (stripParameter (s+ℓ),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (v₀.map (stripParameter (s-ℓ),t)) < ε) ∧
      (∀ s, |s| ≤ 1 → ∀ t : ChordInterval, dist ((w ℓ).map (stripParameter s,t)) (middle.val t) < ε))
    (hδ : 0 ≤ δ) (Mnorm : ℝ) (off : ℝ → StripLp (E := E) 4) (hOff : Tendsto off atTop (𝓝 0))
    (hPacket : ∀ᶠ ℓ : ℝ in atTop,
      ∃ (U : SpatialStripTube I (M := M) δ (Planes ℓ)) (x : StripW1p δ (Planes ℓ) 4),
        x ∈ U.region ∧ U.tube = DirectSplice.tube ψ SL SR eL eR ℓ ∧
        (w ℓ).map = U.map x ∧ cylindricalPhysicalPhase KL KR hδ ℓ eL eR x = 0 ∧
        ‖x‖ ≤ 2*Mnorm*‖off ℓ‖) :
    ∃ L : ℝ, ∀ ℓ ≥ L, ∀ R ≥ L, ∀ a : ℝ,
      (∀ s t, (w ℓ).map (stripParameter s,t) = (w R).map (stripParameter (s+a),t)) →
      ℓ = R ∧ a = 0 := by
  have lu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip := huMap ▸ u₀.smooth
  have lv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v) closedStrip := hvMap ▸ v₀.smooth
  have hNorm (K : InteriorPhaseTest E) (ξ : Point → E) :
      (∫ z, K.cutoff z * K.covector (ξ z) ∂ν) = ∫ z, K.cutoff z * K.covector (ξ z) := by
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
      have h := fun hh : z ∈ tsupport K.cutoff ↦ hz (K.interior hh)
      rw [image_eq_zero_of_notMem_tsupport h,zero_mul])
  have hnL := (hNorm KL (cobordismFixedBoundary_longitudinalField u FL.frame)).symm.trans hNormL
  have hnR := (hNorm KR (cobordismFixedBoundary_longitudinalField v FR.frame)).symm.trans hNormR
  obtain ⟨kL,σL,hσL,hOffL,hReadL,hContL,hDerivL,h0L,hSlopeL⟩ :=
    exists_reverseComponentProbe TL lu KL hnL
  obtain ⟨kR,σR,hσR,hOffR,hReadR,hContR,hDerivR,h0R,hSlopeR⟩ :=
    exists_reverseComponentProbe TR lv KR hnR
  have hWin0 (m : C(Square,M)) :
      reverseProbeWindow 0 m = ⟨stripMap m,SpatialStripTube.continuous_stripMap m⟩ := by
    simp only [reverseProbeWindow,compactStripShift_zero]
  have hRefL : reverseProbePhase (i := i) kL 0 (reverseProbeWindow 0 u₀.map) = 0 := by
    rw [huMap,hWin0]; exact h0L
  have hRefR : reverseProbePhase (i := i) kR 0 (reverseProbeWindow 0 v₀.map) = 0 := by
    rw [hvMap,hWin0]; exact h0R
  have h1L : HasDerivAt (fun s ↦ reverseProbePhase (i := i) kL s (reverseProbeWindow 0 u₀.map)) 1 0 := by
    rw [huMap,hWin0]; exact hSlopeL
  have h1R : HasDerivAt (fun s ↦ reverseProbePhase (i := i) kR s (reverseProbeWindow 0 v₀.map)) 1 0 := by
    rw [hvMap,hWin0]; exact hSlopeR
  have hExt (ε : ℝ) (hε : 0 < ε) : ∀ᶠ ℓ in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (u₀.map (stripParameter (s+ℓ),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (v₀.map (stripParameter (s-ℓ),t)) < ε) :=
    (hPhysical ε hε).mono (fun _ h ↦ ⟨h.1,h.2.1⟩)
  have hC (ε : ℝ) (hε : 0 < ε) := (hPhysical ε hε).mono (fun _ h ↦ h.2.2)
  refine cylindrical_forward_translate_eq_length_of_exact_probeMoments u₀ v₀ hu hv hDistinct w
    hExt hC kL kR hContL hContR hDerivL hDerivR hRefL hRefR h1L h1R ?_
  obtain ⟨RL,_,hRL⟩ := cylindrical_probe_support_longitudinal_bound KL
  obtain ⟨RR,_,hRR⟩ := cylindrical_probe_support_longitudinal_bound KR
  let R := max RL RR
  let ηL := σL/(‖eL.toContinuousLinearMap‖+1)
  let ηR := σR/(‖eR.toContinuousLinearMap‖+1)
  have hη : 0 < min ηL ηR :=
    lt_min (div_pos hσL (by positivity)) (div_pos hσR (by positivity))
  obtain ⟨V,hV,hVal⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm (I := I) (M := M) δ hδ
  have hLim : Tendsto (fun ℓ ↦ (V*(2*Mnorm))*‖off ℓ‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,mul_zero] using hOff.norm.const_mul (V*(2*Mnorm))
  filter_upwards [hPacket,eventually_ge_atTop (R+1),hLim.eventually_lt_const hη] with ℓ hP hLength hSmall
  obtain ⟨U,x,hx,hTube,hMap,hPhase,hNorm⟩ := hP
  have hSize : ‖U.fullBoundedValue x‖ < min ηL ηR := by
    calc
      _ ≤ ‖U.fullBoundedValue‖*‖x‖ := U.fullBoundedValue.le_opNorm x
      _ ≤ V*‖x‖ := mul_le_mul_of_nonneg_right (hVal _ U) (norm_nonneg _)
      _ ≤ V*(2*Mnorm*‖off ℓ‖) := mul_le_mul_of_nonneg_left hNorm hV.le
      _ = (V*(2*Mnorm))*‖off ℓ‖ := by ring
      _ < _ := hSmall
  exact cylindrical_forward_moments_zero_of_same_phase TL TR SL SR hSL hSR ψ eL eR B KL KR kL kR
    hOffL hOffR hReadL hReadR hδ hLength
    (fun z hz ↦ (hRL z hz).trans (le_max_left _ _)) (fun z hz ↦ (hRR z hz).trans (le_max_right _ _))
    U x hx hTube (hSize.trans_le (min_le_left _ _)) (hSize.trans_le (min_le_right _ _)) hPhase (w ℓ).map hMap

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_exact_phase_injection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_exact_phase_injection
