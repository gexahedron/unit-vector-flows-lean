module

public import JainFirst.Floer.RoundDiscRawLinearCoordinates
public import JainFirst.Floer.RoundDiscNativeSmoothCore
public import JainFirst.NativeInterface.V2.Tube
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Native.CompactDiscWeakCompletion
import all JainFirst.NativeInterface.V2.Tube
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Literal constant-disc tubes on the actual embedded tangent plane

The inactive factors in the paper carry constant discs.  Their source is
the native completion with boundary in the original embedded tangent
image, not a separately postulated Sobolev space.  The ordinary real to
complex coordinate equivalence reads this completion using the existing
Morrey representative.  A genuine adapted chart then supplies one finite
radius, the nonlinear tube, and the original boundary support.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 140000

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- The literal native completion with a fixed physical tangent plane,
read in the standard complex model without changing any raw jet slot. -/
def graphConstantDiscNativeEquiv (e : E ≃L[ℝ] C) (P : Submodule ℝ E) :
    W(P) ≃L[ℝ] CompactDiscW1p (p := (q : ℝ≥0∞))
      (fun _ : ℂ ↦ P.map e.toLinearMap) :=
  realCompactDiscJetEquiv e fun _ _ v ↦ by
    constructor
    · rintro ⟨w, hw, h⟩
      exact e.injective h ▸ hw
    · intro hv
      exact ⟨v, hv, rfl⟩

/-- Continuous values of the genuine completed constant-disc coordinates. -/
def graphConstantDiscValue (e : E ≃L[ℝ] C) (P : Submodule ℝ E) (hq : 2 < q) :
    W(P) →L[ℝ] C(K, E) :=
  (e.symm.toContinuousLinearMap.compLeftContinuous ℝ K).comp
    ((representativeL hq).comp ((compactDiscWeakL (fun _ : ℂ ↦ P.map e.toLinearMap)).comp
      (graphConstantDiscNativeEquiv e P).toContinuousLinearMap))

/-- Every genuine smooth jet is read pointwise, including at the boundary. -/
theorem graphConstantDiscValue_represented (e : E ≃L[ℝ] C) (P : Submodule ℝ E)
    (hq : 2 < q) (x : W(P)) {ξ : ℂ → E} (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (x.val : ℂ → E × E × E) =ᵐ[μ] jet ξ) (z : K) :
    graphConstantDiscValue e P hq x z = ξ z := by
  let G := graphConstantDiscNativeEquiv (q := q) e P
  have h := compactDiscRawSlotMapLp_represented e.toContinuousLinearMap x.val hξ hraw
  have hv : (G x).val = compactDiscRawSlotMapLp e.toContinuousLinearMap x.val := rfl
  rw [← hv] at h
  have hread := representativeL_compactDiscWeakL_of_represented
    (fun _ : ℂ ↦ P.map e.toLinearMap) hq (G x) (e ∘ ξ)
    (e.continuous.comp_continuousOn hξ.continuousOn) h z
  change e.symm (representativeL hq (compactDiscWeakL _ (G x)) z) = ξ z
  rw [hread, Function.comp_apply, e.symm_apply_apply]

/-- Completion preserves the original physical tangent condition at every
boundary point. -/
theorem graphConstantDiscValue_mem_boundary (e : E ≃L[ℝ] C) (P : Submodule ℝ E)
    (hq : 2 < q) (x : W(P)) (w : Circle) :
    graphConstantDiscValue e P hq x (circleInclusion w) ∈ P := by
  let G := graphConstantDiscNativeEquiv (q := q) e P
  have h := (mem_boundarySubmodule hq id (fun _ : Circle ↦ P.map e.toLinearMap)).1
    (compactDiscWeakL_mem_boundarySubmodule (fun _ : ℂ ↦ P.map e.toLinearMap) hq (G x)) w
  obtain ⟨v, hv, he⟩ := h
  simp only [id_eq] at he
  change e.symm (representativeL hq (compactDiscWeakL _ (G x)) (circleInclusion w)) ∈ P
  rw [← he]
  change e.symm (e v) ∈ P
  rw [e.symm_apply_apply]
  exact hv

section Chart

variable {H M F : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine boundary chart gives a finite-radius native tube for a
constant disc, on its actual completed tangent-plane source. The hypotheses
are finite-dimensional chart data; no tube or completed realization is assumed. -/
theorem exists_graphConstantDiscTube_fromChart (e : E ≃L[ℝ] C) (P : Submodule ℝ E)
    (hq : 2 < q) (S : Set M) (y : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞)
    (hy : y ∈ ψ.source) (hS : y ∈ S)
    (hflat : ψ.toOpenPartialHomeomorph.IsImage S {v | v.2 = 0})
    (L : E ≃L[ℝ] (F × F)) (hP : ∀ v ∈ P, (L v).2 = 0) :
    ∃ (U core : Set W(P)) (m : W(P) → ℂ → M),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun _ ↦ y) ∧
      TubularChartRealization (I := I) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ W(P)) (W(P)).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      (∀ x ∈ U, ∀ w : Circle, m x w ∈ S) ∧
      ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (m x) closedDisc := by
  classical
  let V := graphConstantDiscValue e P hq
  let G := graphConstantDiscNativeEquiv (q := q) e P
  let f : E → F × F := fun v ↦ ψ y + L v
  have hf : Continuous f := continuous_const.add L.continuous
  have hf₀ : f 0 ∈ ψ.target := by
    simpa [f] using ψ.map_source hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (ψ.open_target.preimage hf) 0 hf₀
  let U : Set W(P) := V ⁻¹' ball 0 r
  let core : Set W(P) := U ∩ G ⁻¹' roundDiscNativeSmoothCore
    (fun _ : ℂ ↦ P.map e.toLinearMap)
  let tube : (Fin 0 → ℝ) × ℂ × E → M := fun v ↦ ψ.symm (f v.2.2)
  let m : W(P) → ℂ → M := fun x z ↦
    if hz : z ∈ K then tube (0, z, V x ⟨z, hz⟩) else y
  have hU : IsOpen U := isOpen_ball.preimage V.continuous
  have h0 : (0 : W(P)) ∈ core := by
    refine ⟨?_, ?_⟩
    · change V 0 ∈ ball 0 r
      simpa only [V.map_zero] using mem_ball_self hr
    · change G 0 ∈ roundDiscNativeSmoothCore _
      rw [G.map_zero]
      exact zero_mem_roundDiscNativeSmoothCore _
  have hd : U ⊆ closure core :=
    ((dense_roundDiscNativeSmoothCore (p := (q : ℝ≥0∞))
      (fun _ : ℂ ↦ P.map e.toLinearMap)).preimage G.toHomeomorph.isOpenMap).open_subset_closure_inter hU
  have hm (x : W(P)) (z : K) : m x z = tube (0, z, V x z) := by
    simp only [m, dite_eq_left z.property]
  have hnorm (x : W(P)) (hx : x ∈ U) (z : K) : ‖V x z‖ < r :=
    (ContinuousMap.norm_coe_le_norm (V x) z).trans_lt (mem_ball_zero_iff.1 hx)
  have hcore (x : W(P)) (hx : x ∈ core) :
      ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ closedDisc ∧
        (x.val : ℂ → E × E × E) =ᵐ[μ] jet ξ := by
    obtain ⟨ξ, hξ, hraw⟩ := hx.2
    have h := compactDiscRawSlotMapLp_represented e.symm.toContinuousLinearMap (G x).val hξ hraw
    have hv : (G x).val = compactDiscRawSlotMapLp e.toContinuousLinearMap x.val := rfl
    rw [hv, compactDiscRawSlotMapLp_symm_left] at h
    exact ⟨e.symm ∘ ξ, e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ, h⟩
  refine ⟨U, core, m, hU, h0, inter_subset_left, hd, ?_, ?_, ?_, ?_⟩
  · funext z
    by_cases hz : z ∈ K
    · change m 0 (⟨z, hz⟩ : K) = y
      rw [hm, V.map_zero]
      change ψ.symm (ψ y + L (0 : E)) = y
      rw [map_zero, add_zero]
      exact ψ.left_inv hy
    · exact dite_eq_right hz
  · refine ⟨V, tube, r, hr, ?_, hcore, ?_, ?_, ?_⟩
    · exact fun ξ x hξ hraw z ↦ graphConstantDiscValue_represented e P hq x hξ hraw z
    · have hC : ContDiff ℝ ∞ (fun v : (Fin 0 → ℝ) × ℂ × E ↦ f v.2.2) :=
        contDiff_const.add (L.toContinuousLinearMap.contDiff.comp contDiff_snd.snd)
      exact ψ.symm.contMDiffOn.comp hC.contMDiff.contMDiffOn
        (fun v hv ↦ hball (mem_ball_zero_iff.2 hv.2.2))
    · exact fun x hx z ↦ ⟨hnorm x hx z, hm x z⟩
    · intro x hx z hz v hv w hw he
      apply L.injective
      exact add_left_cancel (ψ.symm.toOpenPartialHomeomorph.injOn (hball hv) (hball hw) he)
  · intro x hx w
    change m x (circleInclusion w : ℂ) ∈ S
    rw [hm x (circleInclusion w)]
    apply (hflat.symm_apply_mem_iff (hball (mem_ball_zero_iff.2 (hnorm x hx (circleInclusion w))))).2
    have hy₀ : (ψ y).2 = 0 := (hflat.apply_mem_iff hy).2 hS
    change (ψ y).2 + (L (V x (circleInclusion w))).2 = 0
    rw [hy₀, hP _ (graphConstantDiscValue_mem_boundary e P hq x w), add_zero]
  · intro x hx
    obtain ⟨ξ, hξ, hraw⟩ := hcore x hx
    have hread (z : K) : V x z = ξ z := graphConstantDiscValue_represented e P hq x hξ hraw z
    have hC : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (fun z ↦ ψ.symm (f (ξ z))) closedDisc := by
      apply ψ.symm.contMDiffOn.comp
        (contDiffOn_const.add (L.toContinuousLinearMap.contDiff.comp_contDiffOn hξ)).contMDiffOn
      intro z hz
      apply hball
      rw [← hread ⟨z, hz⟩]
      exact mem_ball_zero_iff.2 (hnorm x hx.1 ⟨z, hz⟩)
    exact hC.congr fun z hz ↦ (hm x ⟨z, hz⟩).trans
      (congrArg (fun v ↦ ψ.symm (f v)) (hread ⟨z, hz⟩))

end Chart

section TotallyReal

variable [FiniteDimensional ℝ E]
  {H M F H' N : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Every actual smooth totally real embedding has constant-disc native
tubes with the original embedded tangent image as boundary plane.  The
chart differential is constructed from the adapted chart, not assumed. -/
theorem exists_graphConstantDiscTube_of_totallyReal (e : E ≃L[ℝ] C) (hq : 2 < q)
    (J : ContMDiffAlmostComplexStructure I ⊤ M) (f : N → M)
    (hf : IsTotallyRealEmbedding I' I ∞ J.almostComplexStructureAt f) (p : N) :
    let P : Submodule ℝ E := (mfderiv I' I f p).range
    ∃ (U core : Set W(P)) (m : W(P) → ℂ → M),
      IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      m 0 = (fun _ ↦ f p) ∧
      TubularChartRealization (I := I) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ W(P)) (W(P)).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) U core m ∧
      (∀ x ∈ U, ∀ w : Circle, m x w ∈ range f) ∧
      ∀ x ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (m x) closedDisc := by
  obtain ⟨χ, _, _, _, _, hp, _, hχ⟩ := hf.exists_adaptedChart (by simp) (by simp) p
  let ψ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞ :=
    { χ with contMDiffOn_toFun := hχ.contMDiffOn, contMDiffOn_invFun := hχ.contMDiffOn_symm }
  let L : E ≃L[ℝ] F × F :=
    (ψ.isLocalDiffeomorphAt I 𝓘(ℝ, F × F) ∞ hp).mfderivToContinuousLinearEquiv (by simp)
  have hL : L.toContinuousLinearMap = mfderiv I 𝓘(ℝ, F × F) ψ (f p) := rfl
  apply exists_graphConstantDiscTube_fromChart e (mfderiv I' I f p).range hq
    (range f) (f p) ψ hp ⟨p, rfl⟩ hχ.isImage L
  rintro v ⟨w, rfl⟩
  let A := ContinuousLinearMap.snd ℝ F F
  have hfd := hf.isSmoothEmbedding.contMDiff.mdifferentiableAt (by simp) (x := p)
  have hψd := ψ.mdifferentiableAt (by simp) hp
  have hzero : (A ∘ ψ ∘ f) =ᶠ[𝓝 p] (fun _ ↦ (0 : F)) := by
    filter_upwards [hf.isSmoothEmbedding.contMDiff.continuous.continuousAt.eventually
      (ψ.open_source.mem_nhds hp)] with x hx
    exact (hχ.isImage.apply_mem_iff hx).2 ⟨x, rfl⟩
  have hder := A.hasFDerivAt.hasMFDerivAt.comp p (hψd.hasMFDerivAt.comp p hfd.hasMFDerivAt)
  have hz : mfderiv I' 𝓘(ℝ, F) (A ∘ ψ ∘ f) p = 0 := by
    rw [hzero.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  have hcomp := hder.mfderiv
  rw [hz] at hcomp
  have hw := DFunLike.congr_fun hcomp w
  change (0 : F) =
    (mfderiv I 𝓘(ℝ, F × F) ψ (f p) (mfderiv I' I f p w)).2 at hw
  rw [← hL] at hw
  exact hw.symm

end TotallyReal

end JainFirst.NativeInterface.V2
