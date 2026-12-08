module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableArea
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableFill
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneDisc
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! A positive retained compact charge cannot disappear in the bounded
comparable case. The limiting half-plane is nonconstant, and its genuine
Lagrangian disc compactification has exactly its full finite area. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem boundary_comparable_compact_charge_of_density_limit
    {Z : Set ℂ} (hZ : Z.Finite) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn IC I ∞ v (HP \ Z))
    (hDensity : TendstoLocallyUniformlyOn (fun n ↦ boundaryAreaDensity form (u n) HP)
      (boundaryAreaDensity form v HP) atTop (HP \ Z))
    {a : ℕ → ℂ → ℝ} {Q : Set ℂ}
    (hQ : IsCompact Q) (hQS : Q ⊆ HP \ Z)
    (ha : ∀ n, IntegrableOn (a n) HP)
    (hRead : ∀ᶠ n in atTop, EqOn (a n) (boundaryAreaDensity form (u n) HP) Q)
    {δ : ℝ} (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in Q,a n z) :
    δ ≤ ∫ z in Q,boundaryAreaDensity form v HP z := by
  let S := HP \ Z
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hZ.isClosed.isOpen_compl
  have hCont : ContinuousOn (boundaryAreaDensity form v HP) S := by
    refine (StableExtraction.continuousOn_boundaryAreaDensity form hS (hv.of_le (by simp))).congr ?_
    intro z hz
    simp only [boundaryAreaDensity,S,Set.sdiff_eq,
      mfderivWithin_inter (hZ.isClosed.isOpen_compl.mem_nhds hz.2)]
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hQ.measure_lt_top⟩
  have hUniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hQ).1
    (hDensity.mono hQS)
  obtain ⟨C,hC⟩ := hQ.exists_bound_of_continuousOn (hCont.mono hQS)
  have hConv : Tendsto (fun n ↦ ∫ z in Q,a n z) atTop
      (𝓝 (∫ z in Q,boundaryAreaDensity form v HP z)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun n ↦ ((ha n).mono_set (hQS.trans sdiff_subset)).aestronglyMeasurable)
      ⟨C+1,?_⟩ ?_
    · filter_upwards [hRead,Metric.tendstoUniformlyOn_iff.1 hUniform 1 one_pos] with n hn h
      apply ae_restrict_of_forall_mem hQ.measurableSet
      intro z hz
      have hh := h z hz
      rw [dist_comm,dist_eq_norm] at hh
      rw [hn hz]
      linarith [norm_le_norm_add_norm_sub' (boundaryAreaDensity form (u n) HP z)
        (boundaryAreaDensity form v HP z),hC z hz]
    · exact ae_restrict_of_forall_mem hQ.measurableSet (fun z hz ↦
        (hDensity.tendsto_at (hQS hz)).congr' (hRead.mono fun n hn ↦ (hn hz).symm))
  exact ge_of_tendsto hConv hCharge

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem charged_halfPlane_nonconstant
    {w : ℂ → M} {δ : ℝ} (hδ : 0 < δ)
    (hCharge : δ ≤ ∫ z in HP,boundaryAreaDensity form w HP z) :
    ∃ x ∈ HP, ∃ y ∈ HP, w x ≠ w y := by
  by_contra! hC
  have h0 : (0 : ℂ) ∈ HP := by simp [boundaryHalfPlane]
  have heq : EqOn w (fun _ ↦ w 0) HP := fun z hz ↦ hC z hz 0 h0
  have hD (z : ℂ) (hz : z ∈ HP) : (mfderivWithin IC I w HP z : ℂ →L[ℝ] E) = 0 := by
    have h := mfderivWithin_congr_of_mem (I := IC) (I' := I) heq hz
    rw [mfderivWithin_const,ContinuousLinearMap.comp_zero] at h
    exact h
  have hZ : (∫ z in HP,boundaryAreaDensity form w HP z) = 0 := by
    refine (setIntegral_congr_fun (isClosed_le continuous_const Complex.continuous_im).measurableSet
      (g := fun _ ↦ 0) fun z hz ↦ ?_).trans (by simp)
    change form.eval₂ (w z) ((mfderivWithin IC I w HP z : ℂ →L[ℝ] E) (1 : ℂ))
      ((mfderivWithin IC I w HP z : ℂ →L[ℝ] E) Complex.I) = 0
    rw [hD z hz]
    simp
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_compact_charge_of_density_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_compact_charge_of_density_limit

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.charged_halfPlane_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.charged_halfPlane_nonconstant
