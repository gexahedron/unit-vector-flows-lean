module

public import JainFirst.BoundaryBootstrapRemoval
public import JainFirst.Floer.Cards.MinimalDiscCompactnessInterior
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable

/-!
# Smoothness of C¹ limits at a Lagrangian boundary

A C¹ half-plane solution has a continuous weak derivative up to the real edge.
In a smooth adapted chart the existing boundary bootstrap therefore applies
without any extra Sobolev premise. This concerns regularity of the limit itself.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

/-- A C¹ map on a relative half-plane window satisfying the within equation is a
weak solution there at every exponent. Its weak derivative is the canonical
within derivative, whose continuity supplies the local integrability up to the edge. -/
theorem isWeakCauchyRiemannOn_of_contDiffOn_one_halfPlane
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Ω : Opens ℂ} {u : ℂ → V} {A : V → V →L[ℝ] V} {p : ENNReal}
    (hu : ContDiffOn ℝ 1 u ((Ω : Set ℂ) ∩ boundaryHalfPlane))
    (hcr : ∀ z ∈ (Ω : Set ℂ) ∩ boundaryHalfPlane,
      fderivWithin ℝ u ((Ω : Set ℂ) ∩ boundaryHalfPlane) z I =
        A (u z) (fderivWithin ℝ u ((Ω : Set ℂ) ∩ boundaryHalfPlane) z 1))
    (hsq : ∀ z ∈ (Ω : Set ℂ) ∩ boundaryHalfPlane, ∀ v, A (u z) (A (u z) v) = -v) :
    IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ boundaryHalfPlane) (fun _ ↦ A) 0 u := by
  let S := (Ω : Set ℂ) ∩ boundaryHalfPlane
  let D := fderivWithin ℝ u S
  have hS : UniqueDiffOn ℝ S := by
    rw [show S = boundaryHalfPlane ∩ (Ω : Set ℂ) from inter_comm _ _]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hDc : ContinuousOn D S := hu.continuousOn_fderivWithin hS le_rfl
  apply isWeakCauchyRiemannOn_iff.2
  refine ⟨hu.continuousOn, hu.continuousOn.memLpLoc, D, ?_, hDc.memLpLoc, ?_⟩
  · refine hasWeakFDerivOn_of_hasFDerivAt_off_countable (s := ∅) countable_empty
      (hu.continuousOn.mono interior_subset)
      ((hDc.mono interior_subset).locallyIntegrableOn isOpen_interior.measurableSet) ?_
    intro z hz
    have hn : S ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz.1
    have hd := (hu.contDiffAt hn).differentiableAt one_ne_zero
    simpa only [D, fderivWithin_of_mem_nhds hn] using hd.hasFDerivAt
  · apply ae_restrict_of_forall_mem isOpen_interior.measurableSet
    intro z hz
    change D z 1 + A (u z) (D z I) = 0
    rw [show D z I = A (u z) (D z 1) from hcr z (interior_subset hz),
      hsq z (interior_subset hz), add_neg_cancel]

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [Iₘ.Boundaryless] in
/-- A smooth target chart preserves the within Cauchy–Riemann equation of a C¹
map. The regularity of the curve is only C¹, also at the source boundary. -/
theorem chart_cauchyRiemann_of_contMDiffOn_one
    (ψ : PartialDiffeomorph Iₘ 𝓘(ℝ, V) M V ∞)
    (J : SmoothAlmostComplexStructure Iₘ M) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 1 u S)
    (hm : MapsTo u S ψ.source)
    (hCR : ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) Iₘ u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ u S z (1 : ℂ))) :
    ∀ z ∈ S, fderivWithin ℝ (ψ ∘ u) S z Complex.I =
      J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z))
        (fderivWithin ℝ (ψ ∘ u) S z 1) := by
  intro z hz
  have hdψ := ψ.mdifferentiableAt (by simp) (hm hz)
  have hdψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source (hm hz))
  have hchain := mfderivWithin_comp (u := univ) z hdψ.mdifferentiableWithinAt
    (hu.mdifferentiableOn one_ne_zero z hz) (mapsTo_univ _ _) (hS.uniqueMDiffOn z hz)
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hchain
  have hd (v : ℂ) : fderivWithin ℝ (ψ ∘ u) S z v =
      mfderiv Iₘ 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ u S z v) :=
    DFunLike.congr_fun hchain (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  have hJ := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism
    ψ.toOpenPartialHomeomorph (hm hz) hdψ hdψs
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hJ
  rw [hd Complex.I, hd 1, hCR z hz]
  exact congrArg
    (fun L : TangentSpace Iₘ (u z) →L[ℝ] TangentSpace 𝓘(ℝ, V) (ψ (u z)) ↦
      (L (mfderivWithin 𝓘(ℝ, ℂ) Iₘ u S z (1 : ℂ)) : V)) hJ

variable [FiniteDimensional ℝ E] {F H' N : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- A C¹ pseudoholomorphic half-plane curve with a smooth embedded Lagrangian
trace is smooth up to the real edge. No closedness or area assumption is needed
for this local regularity statement. -/
theorem contMDiffOn_of_contMDiffOn_one_lagrangian_halfPlane
    (hL : hω.IsLagrangianEmbedding I' j) {J : SmoothAlmostComplexStructure Iₘ M}
    (hJ : form.Tames J) {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 1 u (boundaryHalfPlane ∩ Ω))
    (hcr : ∀ z ∈ boundaryHalfPlane ∩ Ω,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ u boundaryHalfPlane z I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ Ω, z.im = 0 → u z ∈ range j) :
    ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ u (boundaryHalfPlane ∩ Ω) := by
  intro x hx
  by_cases hx₀ : x.im = 0
  · obtain ⟨a, ha⟩ := huL x hx.2 hx₀
    obtain ⟨ψ, hp, -, hImage, -, hstd⟩ := exists_lagrangianBoundaryChart hω hJ hL a
    have hpx : u x ∈ ψ.source := ha ▸ hp
    have hnear := (hu.continuousOn x hx) (ψ.open_source.mem_nhds hpx)
    obtain ⟨r, hr, hrm⟩ := Metric.mem_nhdsWithin_iff.1 hnear
    obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.1 hΩ x hx.2
    let t := min r s
    have ht : 0 < t := lt_min hr hs
    let B : Opens ℂ := ⟨ball x t, isOpen_ball⟩
    let S := (B : Set ℂ) ∩ boundaryHalfPlane
    have hsub : S ⊆ boundaryHalfPlane ∩ Ω := fun z hz ↦
      ⟨hz.2, hsΩ (ball_subset_ball (min_le_right _ _) hz.1)⟩
    have hm : MapsTo u S ψ.source := fun z hz ↦
      hrm ⟨ball_subset_ball (min_le_left _ _) hz.1, hsub hz⟩
    have hS : UniqueDiffOn ℝ S := by
      rw [show S = boundaryHalfPlane ∩ (B : Set ℂ) from inter_comm _ _]
      exact (uniqueDiffOn_setOfPred_le_im 0).inter B.isOpen
    have hψu : ContDiffOn ℝ 1 (ψ ∘ u) S := contMDiffOn_iff_contDiffOn.1
      ((ψ.contMDiffOn.of_le (by simp)).comp (hu.mono hsub) hm)
    have hcoord := chart_cauchyRiemann_of_contMDiffOn_one ψ J hS (hu.mono hsub) hm
      (fun z hz ↦ by
        rw [show S = boundaryHalfPlane ∩ (B : Set ℂ) from inter_comm _ _,
          mfderivWithin_inter (B.isOpen.mem_nhds hz.1)]
        exact hcr z (hsub hz))
    have hsq (z : ℂ) (hz : z ∈ S) (v : BoundaryCoordinates (finrank ℝ F)) :
        J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z))
          (J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z)) v) = -v := by
      simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
        (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
          ψ.toOpenPartialHomeomorph (ψ.map_source (hm hz))
          (ψ.mdifferentiableAt (by simp) (ψ.map_target (ψ.map_source (hm hz))))
          (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source (hm hz))) v
    have hw := isWeakCauchyRiemannOn_of_contDiffOn_one_halfPlane (p := 3) hψu hcoord hsq
    have hsm := (contMDiffOn_boundary_of_adaptedChart ψ (by norm_num : (2 : ENNReal) < 3)
      (by norm_num : (3 : ENNReal) ≠ ⊤) hm
      (fun s hs ↦ (hImage.apply_mem_iff (hm ⟨hs, by simp [boundaryHalfPlane]⟩)).2
        (huL s (hsub ⟨hs, by simp [boundaryHalfPlane]⟩).2 (by simp))) hstd hw).1
    exact (hsm x ⟨mem_ball_self ht, hx.1⟩).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (ball_mem_nhds x ht)] with z hz hzb
      exact ⟨hzb, hz.1⟩)
  · have hxi : 0 < x.im := lt_of_le_of_ne hx.1 (Ne.symm hx₀)
    let U := {z : ℂ | 0 < z.im} ∩ Ω
    have hU : IsOpen U := (isOpen_lt continuous_const continuous_im).inter hΩ
    have hsub : U ⊆ boundaryHalfPlane ∩ Ω := fun z hz ↦
      ⟨show 0 ≤ z.im from hz.1.le, hz.2⟩
    have hsm := Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation (I := Iₘ) (v := u) J hU
      (hu.mono hsub) (fun z hz ↦ by
        have hn : boundaryHalfPlane ∈ 𝓝 z := mem_of_superset
          ((isOpen_lt continuous_const continuous_im).mem_nhds hz.1)
          (fun z h ↦ show 0 ≤ z.im from h.le)
        simpa only [mfderivWithin_of_mem_nhds hn] using hcr z (hsub hz))
    exact (hsm.contMDiffAt (hU.mem_nhds ⟨hxi, hx.2⟩)).contMDiffWithinAt

end JainFirst.StableExtraction
