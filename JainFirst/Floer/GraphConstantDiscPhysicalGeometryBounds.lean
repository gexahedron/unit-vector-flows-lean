module

public import JainFirst.Floer.GraphConstantDiscPhysicalGeometry
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.GraphConstantDiscPhysicalGeometry
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Uniform physical bounds for retained constant-disc frames

A smooth ambient inclusion whose derivative reads the original tangent
norm converts the inverse adapted-chart derivative into a continuous
family on one fixed vector space.  Compactness then supplies a genuine
two-sided bound.  An open restriction of the same completed source keeps
all represented values in that compact chart region.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

variable {E F A H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- On every compact chart region, the actual frame and inverse have a
common bound in the original tangent norm.  The norm identity is supplied
by the genuine ambient inclusion (as for the round sphere products). -/
theorem exists_graphDiscChartFrame_bounds_on_compact
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F)
    (ι : M → A) (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι)
    (hnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖mvfderiv I ι y v‖ = ‖tangentSpaceCastModel I y v‖)
    {K : Set F} (hK : IsCompact K) (hKtarget : K ⊆ ψ.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ v,
      ‖graphDiscChartFrame ψ L (ψ.symm s) v‖ ≤
        C * ‖tangentSpaceCastModel I (ψ.symm s) v‖ ∧
      ‖tangentSpaceCastModel I (ψ.symm s) v‖ ≤
        C * ‖graphDiscChartFrame ψ L (ψ.symm s) v‖ := by
  let f : F → A := ι ∘ ψ.symm
  let D (s : F) : E →L[ℝ] A := (fderiv ℝ f s).comp L.toContinuousLinearMap
  have hf : ContDiffOn ℝ ∞ f ψ.target :=
    (hι.comp_contMDiffOn ψ.symm.contMDiffOn).contDiffOn
  have hD : ContinuousOn D ψ.target :=
    (hf.continuousOn_fderiv_of_isOpen ψ.open_target (by simp)).clm_comp continuousOn_const
  have hread (s : F) (hs : s ∈ ψ.target) (v : E) :
      ‖D s v‖ = ‖tangentSpaceCastModel I (ψ.symm s)
        ((graphDiscChartFrame ψ L (ψ.symm s)).symm v)‖ := by
    have hd := mvfderiv_comp_apply s ((hι (ψ.symm s)).mdifferentiableAt (by simp))
      (ψ.symm.mdifferentiableAt (by simp) hs) (L v)
    have hder : fderiv ℝ f s (L v) = mvfderiv I ι (ψ.symm s)
        (mfderiv 𝓘(ℝ, F) I ψ.symm s (L v)) :=
      (TauCeti.mvfderiv_eq_fderiv_apply f s (L v)).symm.trans hd
    have hinv := graphDiscChartFrame_symm_apply ψ L (ψ.map_target hs) v
    rw [ψ.right_inv hs] at hinv
    change ‖fderiv ℝ f s (L v)‖ = _
    rw [hder, ← hinv]
    exact hnorm _ _
  have hinj (s : F) (hs : s ∈ K) : Injective (D s) := by
    apply (D s).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D s v = 0 at hv
    have h := hread s (hKtarget hs) v
    rw [hv, norm_zero, eq_comm, norm_eq_zero] at h
    apply (graphDiscChartFrame ψ L (ψ.symm s)).symm.injective
    apply (tangentSpaceCastModel I (ψ.symm s)).injective
    simpa only [map_zero] using h
  obtain ⟨C, hC, hbound⟩ := V4.exists_norm_bounds_of_compact_injective_family
    hK D (hD.mono hKtarget) hinj
  refine ⟨C, hC, fun s hs v ↦ ?_⟩
  have h := hbound s hs (graphDiscChartFrame ψ L (ψ.symm s) v)
  rw [hread s (hKtarget hs), ContinuousLinearEquiv.symm_apply_apply] at h
  exact ⟨h.2, h.1⟩

variable {C : Type} [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- A neighbourhood of zero in the same completion gives uniform frame
bounds for the retained constant-disc map.  The returned restriction
changes neither the physical map nor its frame. -/
theorem exists_graphConstantDisc_frameBounds_restriction
    (e : E ≃L[ℝ] C) (P : Submodule ℝ E) (hq : 2 < q)
    {J : SmoothAlmostComplexStructure I M} {centre : ℂ → M} {support : Set M}
    (d : GraphDiscSection (p := (q : ℝ≥0∞)) (fun _ ↦ P) J centre support)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (L : E ≃L[ℝ] F)
    (y : M) (hy : y ∈ ψ.source)
    (hmap : ∀ x ∈ d.U, ∀ z : K,
      d.map x z = ψ.symm (ψ y + L (graphConstantDiscValue e P hq x z)))
    (hframe : ∀ x ∈ d.U, ∀ z : K,
      d.frame x z = graphDiscChartFrame ψ L (d.map x z))
    (ι : M → A) (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι)
    (hnorm : ∀ (a : M) (v : TangentSpace I a),
      ‖mvfderiv I ι a v‖ = ‖tangentSpaceCastModel I a v‖) :
    ∃ U' : Set W(P), IsOpen U' ∧ 0 ∈ U' ∧ U' ⊆ d.U ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x ∈ U', ∀ z ∈ closedDisc, ∀ v,
        ‖d.frame x z v‖ ≤ B * ‖tangentSpaceCastModel I (d.map x z) v‖ ∧
        ‖tangentSpaceCastModel I (d.map x z) v‖ ≤ B * ‖d.frame x z v‖ := by
  let V := graphConstantDiscValue e P hq
  let f (v : E) : F := ψ y + L v
  have hf : Continuous f := continuous_const.add L.continuous
  have hf0 : f 0 ∈ ψ.target := by
    simpa only [f, map_zero, add_zero] using ψ.map_source hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (ψ.open_target.preimage hf) 0 hf0
  let Kf : Set F := f '' closedBall (0 : E) (r / 2)
  have hKf : IsCompact Kf := (isCompact_closedBall (0 : E) (r / 2)).image hf
  have htarget : Kf ⊆ ψ.target := by
    rintro s ⟨v, hv, rfl⟩
    exact hball (mem_ball.2 ((mem_closedBall.1 hv).trans_lt (half_lt_self hr)))
  obtain ⟨B, hB, hbound⟩ := exists_graphDiscChartFrame_bounds_on_compact
    ψ L ι hι hnorm hKf htarget
  let U' : Set W(P) := d.U ∩ V ⁻¹' ball 0 (r / 2)
  have hU' : IsOpen U' := d.open_U.inter (isOpen_ball.preimage V.continuous)
  have h0' : (0 : W(P)) ∈ U' := by
    refine ⟨d.core_subset d.zero_core, ?_⟩
    change V 0 ∈ ball 0 (r / 2)
    rw [V.map_zero]
    exact mem_ball_self (half_pos hr)
  refine ⟨U', hU', h0', inter_subset_left, B, hB, ?_⟩
  intro x hx z hz v
  let z' : K := ⟨z, hz⟩
  have hv : V x z' ∈ closedBall (0 : E) (r / 2) :=
    mem_closedBall_zero_iff.2 ((ContinuousMap.norm_coe_le_norm (V x) z').trans
      (mem_ball_zero_iff.1 hx.2).le)
  have h := hbound (f (V x z')) ⟨V x z', hv, rfl⟩
  rw [hframe x hx.1 z', hmap x hx.1 z']
  exact h v

end JainFirst.NativeInterface.V2
