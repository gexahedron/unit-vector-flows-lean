module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableFootprint
public import JainFirst.StableExtraction2HalfPlane
public import JainFirst.StableExtractionReparametrize
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! The actual comparable affine dilation preserves the closed
half-plane and its literal real label. The same dilation transports its
original graph equation and squared-scale area density on each window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem boundary_comparable_affine_window_data
    {u : ℂ → M} {O : Set ℂ} (hO : IsOpen O)
    (hu : ContMDiffOn IC I ∞ u (HP ∩ O))
    (hCR : ∀ z ∈ HP ∩ O, mfderivWithin IC I u HP z Complex.I =
      J (u z) (mfderivWithin IC I u HP z (1 : ℂ)))
    {L : Set M} (hLabel : ∀ z ∈ O,z.im = 0 → u z ∈ L)
    {K : Set M} (hK : MapsTo u (HP ∩ O) K)
    {c : ℂ} (hc : c.im = 0) {d : ℝ} (hd : 0 < d) :
    let a := planeRescale c d
    let V := a ⁻¹' O
    let w := u ∘ a
    IsOpen V ∧ ContMDiffOn IC I ∞ w (HP ∩ V) ∧ MapsTo w (HP ∩ V) K ∧
    (∀ z ∈ V,z.im = 0 → w z ∈ L) ∧
    (∀ z ∈ HP ∩ V, mfderivWithin IC I w HP z Complex.I =
      J (w z) (mfderivWithin IC I w HP z (1 : ℂ))) ∧
    EqOn (boundaryAreaDensity form w HP)
      (fun z ↦ d^2 * boundaryAreaDensity form u HP (a z)) (HP ∩ V) := by
  let a := planeRescale c d
  let V := a ⁻¹' O
  let w := u ∘ a
  have ha : ContDiff ℝ ∞ a := by
    change ContDiff ℝ ∞ (fun z : ℂ ↦ c+d • z)
    fun_prop
  have hV : IsOpen V := hO.preimage ha.continuous
  have him (z : ℂ) : (a z).im = d*z.im := by
    simp only [a,planeRescale,add_im,Complex.smul_im,hc,zero_add,smul_eq_mul]
  have hMap : MapsTo a (HP ∩ V) (HP ∩ O) := by
    intro z hz
    exact ⟨by change 0 ≤ (a z).im; rw [him]; exact mul_nonneg hd.le hz.1,hz.2⟩
  have hw : ContMDiffOn IC I ∞ w (HP ∩ V) := hu.comp ha.contMDiff.contMDiffOn hMap
  have hU : UniqueDiffOn ℝ (HP ∩ V) := (uniqueDiffOn_setOfPred_le_im 0).inter hV
  refine ⟨hV,hw,hK.comp hMap,?_,?_,?_⟩
  · exact fun z hz hi ↦ hLabel (a z) hz (by rw [him,hi,mul_zero])
  · intro z hz
    have haD := (hasDerivAt_planeRescale c d z).differentiableAt
    have h := cauchyRiemann_comp_complex (J := J) (hU z hz) hMap haD
      (hu.mdifferentiableOn (by simp) _ (hMap hz))
      (by
        rw [mfderivWithin_inter (hO.mem_nhds (hMap hz).2)]
        exact hCR _ (hMap hz))
    rw [mfderivWithin_inter (hV.mem_nhds hz.2)] at h
    exact h
  · intro z hz
    have h := boundaryAreaDensity_comp_complex form (hU z hz) hMap
      (hasDerivAt_planeRescale c d z).differentiableAt
      (hu.mdifferentiableOn (by simp) _ (hMap hz))
    have had : deriv a z = (d : ℂ) := (hasDerivAt_planeRescale c d z).deriv
    simp only [boundaryAreaDensity,mfderivWithin_inter (hV.mem_nhds hz.2),
      mfderivWithin_inter (hO.mem_nhds (hMap hz).2),had,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,smul_eq_mul] at h
    exact h

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_affine_window_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_affine_window_data
