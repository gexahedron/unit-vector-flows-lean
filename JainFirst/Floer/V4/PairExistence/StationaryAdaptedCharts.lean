module

public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension
import Mathlib.LinearAlgebra.Projection
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Normalized simultaneous charts

A simultaneous boundary chart can be postcomposed by a linear equivalence to
prescribe its derivative at the corner. The coordinate boundary submodules
are the exact differential images of the embedded tangent spaces at every point.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E W F H M K N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ F K}

/-- The frame given by the actual differential of a smooth local chart. -/
def partialChartFrame
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (x : M) (hx : x ∈ ψ.source) :
    TangentSpace I x ≃L[ℝ] W :=
  Classical.choose (ψ.isInvertible_mfderiv (by simp) hx)

theorem partialChartFrame_toContinuousLinearMap
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (x : M) (hx : x ∈ ψ.source) :
    (partialChartFrame ψ x hx).toContinuousLinearMap = mfderiv I 𝓘(ℝ, W) ψ x :=
  Classical.choose_spec (ψ.isInvertible_mfderiv (by simp) hx)

theorem partialChartFrame_symm_apply
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (x : M) (hx : x ∈ ψ.source) (v : W) :
    (partialChartFrame ψ x hx).symm v = mfderiv 𝓘(ℝ, W) I ψ.symm (ψ x) v := by
  let e := partialChartFrame ψ x hx
  have h := ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hx (e.symm v)
  have h' : (mfderiv I 𝓘(ℝ, W) ψ x (e.symm v) : W) = v :=
    (DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hx) (e.symm v)).symm.trans
      (e.apply_symm_apply v)
  exact ((congrArg (fun a : W ↦ mfderiv 𝓘(ℝ, W) I ψ.symm (ψ x) a) h').symm.trans h).symm

/-- A centered partial chart can be normalized to a given linear frame. All its
linear boundary images are transported by the same constant map. -/
theorem exists_normalized_partialChart
    (χ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) {x : M}
    (hx : x ∈ χ.source) (hzero : χ x = 0) (e : TangentSpace I x ≃L[ℝ] E) :
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hψ : x ∈ ψ.source)
      (L : W ≃L[ℝ] E),
      ψ.source = χ.source ∧ ψ x = 0 ∧ partialChartFrame ψ x hψ = e ∧
      ∀ (S : Set M) (P : Submodule ℝ W),
        χ.toOpenPartialHomeomorph.IsImage S P →
        ψ.toOpenPartialHomeomorph.IsImage S (P.map L.toLinearMap) := by
  let L := (partialChartFrame χ x hx).symm.trans e
  let l := (L.toDiffeomorph : W ≃ₘ^∞⟮𝓘(ℝ, W), 𝓘(ℝ, E)⟯ E).toPartialDiffeomorph
  let ψ := χ.trans l
  have hl : l.source = univ := rfl
  have hs : ψ.source = χ.source := by
    rw [show ψ.source = χ.source ∩ χ ⁻¹' l.source from rfl, hl]
    simp
  have hcoe : (ψ : M → E) = L ∘ χ := by
    rw [show (ψ : M → E) = l ∘ χ from rfl]
    rfl
  have hψ : x ∈ ψ.source := hs ▸ hx
  refine ⟨ψ, hψ, L, hs, ?_, ?_, ?_⟩
  · rw [hcoe, Function.comp_apply, hzero, map_zero]
  · ext v
    have hcomp := mfderiv_comp x L.toContinuousLinearMap.differentiableAt.mdifferentiableAt
      (χ.mdifferentiableAt (by simp) hx)
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hcomp
    have hd : (mfderiv I 𝓘(ℝ, E) ψ x v : E) =
        L (mfderiv I 𝓘(ℝ, W) χ x v) :=
      (congrArg (fun f : M → E ↦ (mfderiv I 𝓘(ℝ, E) f x v : E)) hcoe).trans
        (DFunLike.congr_fun hcomp v)
    change (partialChartFrame ψ x hψ).toContinuousLinearMap v = e v
    refine (DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hψ) v).trans
      (hd.trans ?_)
    have hχv := DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap χ x hx) v
    exact (congrArg L hχv.symm).trans
      (congrArg e ((partialChartFrame χ x hx).symm_apply_apply v))
  · intro S P hS y hy
    have hy' : y ∈ χ.source := hs ▸ hy
    change ψ y ∈ P.map L.toLinearMap ↔ y ∈ S
    rw [hcoe, Function.comp_apply, ← hS hy']
    constructor
    · rintro ⟨v, hv, hvy⟩
      change χ y ∈ P
      have hEq : v = χ y := L.injective hvy
      exact hEq ▸ hv
    · intro hyP
      exact ⟨χ y, hyP, rfl⟩

variable [FiniteDimensional ℝ W]

/-- If an embedded submanifold is sent to a linear submodule in a local chart,
its actual tangent image in the chart is that whole submodule. -/
theorem adaptedChart_mfderiv_range [J.Boundaryless]
    {i : N → M} (hi : IsSmoothEmbedding J I ∞ i) {a : N}
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞} (ha : i a ∈ ψ.source)
    {P : Submodule ℝ W} (hP : ψ.toOpenPartialHomeomorph.IsImage (range i) P) :
    (mfderiv J 𝓘(ℝ, W) (ψ ∘ i) a).range = P := by
  have hψ := (ψ.contMDiffOn _ ha).contMDiffAt (ψ.open_source.mem_nhds ha)
  have hia := hi.isImmersion.contMDiff a
  have hfi := hψ.comp a hia
  apply le_antisymm
  · obtain ⟨Q, hPQ⟩ := Submodule.exists_isCompl P
    let π := (Q.projection P hPQ.symm).toContinuousLinearMap
    have hzero (x : W) : π x = 0 ↔ x ∈ P :=
      Submodule.projection_apply_eq_zero_iff hPQ.symm
    have hEq : (π ∘ (ψ ∘ i) : N → W) =ᶠ[𝓝 a] fun _ ↦ 0 := by
      filter_upwards [hia.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds ha)]
        with b hb
      exact (hzero _).2 ((hP hb).2 (mem_range_self b))
    have hd := hEq.mfderiv_eq (I := J) (I' := 𝓘(ℝ, W))
    rw [mfderiv_comp a π.differentiableAt.mdifferentiableAt
      (hfi.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv,
      mfderiv_const] at hd
    rintro _ ⟨v, rfl⟩
    exact (hzero _).1 (DFunLike.congr_fun hd v)
  · intro v hv
    let v' : W := v
    let q : ℝ → W := fun t ↦ ψ (i a) + t • v'
    have hq : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hq₀ : q 0 = ψ (i a) := by simp [q]
    have hqt : q 0 ∈ ψ.target := hq₀ ▸ ψ.map_source ha
    let g := ψ.symm ∘ q
    have hg : ContMDiffAt 𝓘(ℝ) I ∞ g 0 :=
      ((ψ.symm.contMDiffOn _ hqt).contMDiffAt (ψ.open_target.mem_nhds hqt)).comp 0
        hq.contDiffAt.contMDiffAt
    have hg₀ : g 0 = i a := by
      change ψ.symm (q 0) = _
      rw [hq₀]
      exact ψ.toPartialEquiv.left_inv ha
    have hqnear := hq.continuous.continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds hqt)
    have hgrange : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ range i := by
      filter_upwards [hqnear] with t ht
      exact (hP.symm_apply_mem_iff ht).2 (P.add_mem ((hP ha).2 (mem_range_self a))
        (P.smul_mem t hv))
    obtain ⟨c, hc, hc₀, hic⟩ := IsImmersionAt.exists_contMDiffAt_comp_eventuallyEq
      (hi.isImmersion.isImmersionAt a) hi.isEmbedding hg hg₀ hgrange
    have he : ((ψ ∘ i) ∘ c) =ᶠ[𝓝 (0 : ℝ)] q := by
      filter_upwards [hic, hqnear] with t ht htt
      change ψ ((i ∘ c) t) = q t
      rw [ht]
      exact ψ.toPartialEquiv.right_inv htt
    have hd := he.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, W))
    rw [mfderiv_comp _ (hc₀.symm ▸ hfi.mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp)), hc₀, mfderiv_eq_fderiv] at hd
    have hqD : HasFDerivAt q ((1 : ℝ →L[ℝ] ℝ).smulRight v') 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const v' |>.const_add _
    rw [hqD.fderiv] at hd
    refine ⟨mfderiv 𝓘(ℝ) J c 0 1, ?_⟩
    have h := DFunLike.congr_fun hd (1 : ℝ)
    change (mfderiv J 𝓘(ℝ, W) (ψ ∘ i) a)
      (mfderiv 𝓘(ℝ) J c 0 1) = (1 : ℝ) • v' at h
    exact h.trans (one_smul ℝ v')

/-- The same tangent identity, in the frame given by the chart differential. -/
theorem adaptedChart_frame_tangent [J.Boundaryless]
    {i : N → M} (hi : IsSmoothEmbedding J I ∞ i) {a : N}
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞} (ha : i a ∈ ψ.source)
    {P : Submodule ℝ W} (hP : ψ.toOpenPartialHomeomorph.IsImage (range i) P) :
    (mfderiv J I i a).range.map (partialChartFrame ψ (i a) ha).toLinearMap = P := by
  rw [← adaptedChart_mfderiv_range hi ha hP, mfderiv_comp a
    (ψ.mdifferentiableAt (by simp) ha)
    ((hi.isImmersion.contMDiff a).mdifferentiableAt (by simp)),
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  congr 1
  exact congrArg ContinuousLinearMap.toLinearMap
    (partialChartFrame_toContinuousLinearMap ψ (i a) ha)

end JainFirst.Floer.V4
