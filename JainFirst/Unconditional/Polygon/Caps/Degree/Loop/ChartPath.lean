module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.ConstantSign
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Floer.V4.PairExistence.OrientedPathFrame
public import JainFirst.Floer.Strip
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The orientation of an embedded oriented brane read in an adapted chart along a path (CD-5, step P, generic)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11h: in a chart `ψ` that straightens an embedded oriented
brane `i : N → M` to a linear plane `P` (`ψ.IsImage (range i) P`), the positively oriented frames
`d(ψ ∘ i)_p ∘ β⁻¹` all induce ONE orientation of `P` along any path of the brane inside the chart source.

* `equivFun_symm_eq_comp_of_orientation`: two bases with the same orientation differ by a change of positive determinant;
* **`chartFrame_pos_of_path`**: for a path `c` of brane points in the chart source from `i p₀` to `i q₁` and positively
  oriented bases `β₀` at `p₀`, `b₁` at `q₁`, the chart frame at `p₀` is the chart frame at `q₁` composed with a change of
  positive determinant (bundle frame `exists_continuous_oriented_bundleFrame`, tangent-map continuity of `ψ ∘ i` on the
  open set `i⁻¹ ψ.source`, ranges `adaptedChart_mfderiv_range`, constant sign `exists_pos_of_continuous_frames`).
-/

public noncomputable section

open Bundle Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4

/-- Two bases with the same orientation differ by a change of positive determinant. -/
theorem equivFun_symm_eq_comp_of_orientation {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (e e' : Basis ι ℝ U) (h : e.orientation = e'.orientation) :
    ∃ Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      (e'.equivFun.symm : (ι → ℝ) →ₗ[ℝ] U) = (e.equivFun.symm : (ι → ℝ) →ₗ[ℝ] U) ∘ₗ Q ∧
        0 < LinearMap.det Q := by
  refine ⟨(e'.equivFun.symm.trans e.equivFun).toLinearMap, ?_, ?_⟩
  · refine LinearMap.ext fun v ↦ ?_
    simp
  · have hmat : LinearMap.toMatrix' (e'.equivFun.symm.trans e.equivFun).toLinearMap = e.toMatrix e' := by
      ext k j
      rw [LinearMap.toMatrix'_apply, Basis.toMatrix_apply]
      have hs : e'.equivFun.symm (Pi.single j 1) = e' j := by
        rw [LinearEquiv.symm_apply_eq]
        funext k
        rw [Basis.equivFun_self]
        simp [Pi.single_apply, eq_comm]
      change e.equivFun (e'.equivFun.symm (Pi.single j 1)) k = _
      rw [hs]
      rfl
    rw [← LinearMap.det_toMatrix', hmat, ← Basis.det_apply]
    exact (Basis.orientation_eq_iff_det_pos e e').1 h

variable {E W F H M K N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless] [IsManifold J 1 N]

/-- **Constancy of the chart orientation of an oriented embedded brane along a path in the chart source.** -/
theorem chartFrame_pos_of_path {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (o : TauCeti.Manifold.Orientation J N ι) {i : N → M} (hi : IsSmoothEmbedding J I ∞ i)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞} {P : Submodule ℝ W}
    (hP : ψ.toOpenPartialHomeomorph.IsImage (range i) P)
    (c : C(ChordInterval, M)) (hc : ∀ t, c t ∈ range i) (hsrc : ∀ t, c t ∈ ψ.source)
    {q₁ : N} (hq₁ : i q₁ = c chordFinish) (b₁ : Basis ι ℝ (TangentSpace J q₁))
    (hb₁ : b₁.orientation = o.orientationAt q₁)
    {p₀ : N} (hp₀ : i p₀ = c chordStart) (β₀ : Basis ι ℝ (TangentSpace J p₀))
    (hβ₀ : β₀.orientation = o.orientationAt p₀) :
    ∃ Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      (mfderiv J 𝓘(ℝ, W) (ψ ∘ i) p₀).toLinearMap ∘ₗ (β₀.equivFun.symm : (ι → ℝ) →ₗ[ℝ] TangentSpace J p₀) =
        ((mfderiv J 𝓘(ℝ, W) (ψ ∘ i) q₁).toLinearMap ∘ₗ
          (b₁.equivFun.symm : (ι → ℝ) →ₗ[ℝ] TangentSpace J q₁)) ∘ₗ Q ∧
        0 < LinearMap.det Q := by
  let : ContractibleSpace ChordInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let : PreconnectedSpace ChordInterval :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  let Φ : N → W := ψ ∘ i
  let S : Set N := i ⁻¹' ψ.source
  have hS : IsOpen S := ψ.open_source.preimage hi.isEmbedding.continuous
  have hΦ : ContMDiffOn J 𝓘(ℝ, W) ∞ Φ S :=
    ψ.contMDiffOn.comp hi.isImmersion.contMDiff.contMDiffOn fun _ h ↦ h
  -- lift the path and choose one positive bundle frame along it
  let w : C(ChordInterval, range i) := ⟨fun t ↦ ⟨c t, hc t⟩, c.continuous.subtype_mk _⟩
  let e := hi.isEmbedding.toHomeomorph
  let p : C(ChordInterval, N) := ⟨fun t ↦ e.symm (w t), e.symm.continuous.comp w.continuous⟩
  have hp (t : ChordInterval) : i (p t) = c t := congrArg Subtype.val (e.apply_symm_apply (w t))
  have hpS (t : ChordInterval) : p t ∈ S := by
    change i (p t) ∈ ψ.source
    rw [hp]
    exact hsrc t
  obtain ⟨β, hβ, hV⟩ := exists_continuous_oriented_bundleFrame p o.toVectorBundleOrientation o.card_eq
  have hβ' (t : ChordInterval) : (β t).orientation = o.orientationAt (p t) :=
    (hβ t).trans (o.toVectorBundleOrientation_apply (p t))
  -- the frames read in the chart
  let Fr : ChordInterval → (ι → ℝ) →L[ℝ] W := fun t ↦
    (mfderiv J 𝓘(ℝ, W) Φ (p t)).comp (β t).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hmd (x : N) (hx : x ∈ S) : MDifferentiableAt J 𝓘(ℝ, W) Φ x :=
    (hΦ.contMDiffAt (hS.mem_nhds hx)).mdifferentiableAt (by simp)
  have hFr : Continuous Fr := by
    refine continuous_clm_apply.2 fun a ↦ ?_
    have hBase : Continuous (fun t : ChordInterval ↦ (t, a)) := continuous_id.prodMk continuous_const
    have hT := (hΦ.continuousOn_tangentMapWithin (by simp) hS.uniqueMDiffOn).comp_continuous
      (hV.comp hBase) (fun t ↦ hpS t)
    have hT' : Continuous fun t : ChordInterval ↦
        tangentMap J 𝓘(ℝ, W) Φ (TotalSpace.mk' F (p t) ((β t).equivFun.symm a)) := by
      refine hT.congr fun t ↦ ?_
      exact tangentMapWithin_eq_tangentMap (hS.uniqueMDiffOn _ (hpS t))
        (hmd _ (hpS t))
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, W)).continuous.comp hT').snd
  have hrange (x : N) (hx : x ∈ S) : (mfderiv J 𝓘(ℝ, W) Φ x).range = P :=
    adaptedChart_mfderiv_range hi hx hP
  have hinjD (x : N) (hx : x ∈ S) : Injective (mfderiv J 𝓘(ℝ, W) Φ x) := by
    have hd := mfderiv_comp x (ψ.mdifferentiableAt (by simp) hx)
      ((hi.isImmersion.contMDiff x).mdifferentiableAt (by simp))
    change Injective (mfderiv J 𝓘(ℝ, W) (ψ ∘ i) x)
    rw [hd]
    have hψ : Injective (mfderiv I 𝓘(ℝ, W) ψ (i x)) := by
      rw [← partialChartFrame_toContinuousLinearMap ψ (i x) hx]
      exact (partialChartFrame ψ (i x) hx).injective
    exact hψ.comp (hi.isImmersion.mfderiv_injective (by simp) x)
  have hFinj (t : ChordInterval) : Injective (Fr t) :=
    (hinjD _ (hpS t)).comp (β t).equivFun.symm.injective
  -- the reference frame at the end point
  have hq₁S : q₁ ∈ S := by
    change i q₁ ∈ ψ.source
    rw [hq₁]
    exact hsrc _
  let Bq : (ι → ℝ) →ₗ[ℝ] W := (mfderiv J 𝓘(ℝ, W) Φ q₁).toLinearMap ∘ₗ
    (b₁.equivFun.symm : (ι → ℝ) →ₗ[ℝ] TangentSpace J q₁)
  have hBq : Injective Bq := (hinjD _ hq₁S).comp b₁.equivFun.symm.injective
  have hBrange : LinearMap.range Bq = P := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 b₁.equivFun.symm.surjective, Submodule.map_top]
    exact hrange _ hq₁S
  have hFr_range (t : ChordInterval) :
      LinearMap.range (Fr t : (ι → ℝ) →ₗ[ℝ] W) ≤ LinearMap.range Bq := by
    rw [hBrange]
    change LinearMap.range ((mfderiv J 𝓘(ℝ, W) Φ (p t)).toLinearMap ∘ₗ
      ((β t).equivFun.symm : (ι → ℝ) →ₗ[ℝ] TangentSpace J (p t))) ≤ P
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 (β t).equivFun.symm.surjective, Submodule.map_top]
    exact (hrange _ (hpS t)).le
  -- the comparison at one point of the brane
  have same : ∀ (x y : N) (hxy : x = y) (γ : Basis ι ℝ (TangentSpace J x))
      (γ' : Basis ι ℝ (TangentSpace J y)), γ.orientation = o.orientationAt x →
      γ'.orientation = o.orientationAt y →
      ∃ Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
        (mfderiv J 𝓘(ℝ, W) Φ x).toLinearMap ∘ₗ (γ.equivFun.symm : (ι → ℝ) →ₗ[ℝ] TangentSpace J x) =
          ((mfderiv J 𝓘(ℝ, W) Φ y).toLinearMap ∘ₗ
            (γ'.equivFun.symm : (ι → ℝ) →ₗ[ℝ] TangentSpace J y)) ∘ₗ Q ∧ 0 < LinearMap.det Q := by
    intro x y hxy γ γ' hγ hγ'
    subst hxy
    obtain ⟨Q, hQ, hdet⟩ := equivFun_symm_eq_comp_of_orientation γ' γ (hγ'.trans hγ.symm)
    exact ⟨Q, by rw [hQ]; rfl, hdet⟩
  have hp1 : p chordFinish = q₁ := hi.isEmbedding.injective ((hp _).trans hq₁.symm)
  have hp0 : p₀ = p chordStart := hi.isEmbedding.injective (hp₀.trans (hp _).symm)
  obtain ⟨Q₁, hQ₁, hdet₁⟩ := same (p chordFinish) q₁ hp1 (β chordFinish) b₁ (hβ' _) hb₁
  obtain ⟨Q₀, hQ₀, hdet₀⟩ := exists_pos_of_continuous_frames Bq hBq Fr hFr hFinj hFr_range
    chordFinish chordStart ⟨Q₁, hQ₁, hdet₁⟩
  obtain ⟨Q', hQ', hdet'⟩ := same p₀ (p chordStart) hp0 β₀ (β chordStart) hβ₀ (hβ' _)
  refine ⟨Q₀ ∘ₗ Q', ?_, ?_⟩
  · change _ = Bq ∘ₗ (Q₀ ∘ₗ Q')
    rw [hQ']
    change (Fr chordStart : (ι → ℝ) →ₗ[ℝ] W) ∘ₗ Q' = _
    rw [hQ₀]
    rfl
  · rw [LinearMap.det_comp]
    exact mul_pos hdet₀ hdet'

end JainFirst.Unconditional.Polygon.Caps.Degree
