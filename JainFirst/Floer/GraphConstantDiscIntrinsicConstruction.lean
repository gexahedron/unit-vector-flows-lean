module

public import JainFirst.Floer.GraphConstantDiscIntrinsicAttachment
public import JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates
public import JainFirst.Floer.GraphConstantDiscIntrinsicEvaluation
import all JainFirst.Floer.GraphConstantDiscMarkedAttachment
import all JainFirst.Floer.GraphConstantDiscMarkedSection
public import JainFirst.Floer.GraphConstantDiscCoordinates
public import JainFirst.Floer.GraphConstantDiscFredholm
public import JainFirst.Floer.GraphDiscSectionRegularity
public import JainFirst.Floer.GraphConstantDiscSection
public import JainFirst.Floer.GraphDiscSection
public import JainFirst.Floer.GraphDiscRegroupTube
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all JainFirst.Floer.GraphConstantDiscCoordinates
import all JainFirst.Floer.GraphConstantDiscFredholm
import all JainFirst.Floer.GraphDiscSectionRegularity
import all JainFirst.Floer.GraphConstantDiscSection
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphConstantDiscTube
import all JainFirst.Floer.GraphDiscCoefficientResidual
import all JainFirst.Floer.RoundDiscNativeSmoothCore

/-!
# Retained smooth adapted coordinates of the actual constant section

The same adapted chart constructs the original completed regular
section and its nonlinear zero chart to the actual support. The zero
chart reads every completed solution as its literal constant physical
map; the full derivative, represented core and tube remain attached.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E C F H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- Construct the actual constant-disc nonlinear section on its original
completed tangent-plane source, together with the same physical tube. -/
theorem exists_graphConstantDiscIntrinsicCoordinates_fromChart (e : E ≃L[ℝ] C)
    (P : Submodule ℝ E) (hq : 2 < q) (J : SmoothAlmostComplexStructure I M)
    (S : Set M) (y : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞)
    (hy : y ∈ ψ.source) (hS : y ∈ S)
    (hflat : ψ.toOpenPartialHomeomorph.IsImage S {v | v.2 = 0})
    (L : E ≃L[ℝ] (F × F)) (hP : ∀ v, (L v).2 = 0 ↔ v ∈ P)
    (hJ : J.chartPushforward ψ.toOpenPartialHomeomorph (ψ y) =
      (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F)) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J
      y S (Module.finrank ℝ F),
      Nonempty (GraphConstantDiscIntrinsicCoordinates (F := F) e hq d) := by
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
  have hT : TubularChartRealization (I := I) closedDisc μ (q : ℝ≥0∞) jet
      (ContinuousLinearMap.id ℝ W(P)) W(P).subtypeL
      (fun _ ↦ (0 : Fin 0 → ℝ)) U core m := by
    refine ⟨V, tube, r, hr, ?_, hcore, ?_, ?_, ?_⟩
    · exact fun ξ x hξ hraw z ↦ graphConstantDiscValue_represented e P hq x hξ hraw z
    · have hC : ContDiff ℝ ∞ (fun v : (Fin 0 → ℝ) × ℂ × E ↦ f v.2.2) :=
        contDiff_const.add (L.toContinuousLinearMap.contDiff.comp contDiff_snd.snd)
      exact ψ.symm.contMDiffOn.comp hC.contMDiff.contMDiffOn
        (fun v hv ↦ hball (mem_ball_zero_iff.2 hv.2.2))
    · exact fun x hx z ↦ ⟨hnorm x hx z, hm x z⟩
    · intro x hx z hz v hv w hw he
      apply L.injective
      exact add_left_cancel (ψ.symm.toOpenPartialHomeomorph.injOn (hball hv) (hball hw) he)
  have hC := graphDiscTube_core_smooth (fun _ : ℂ ↦ P) inter_subset_left hT
  let A := graphDiscChartCoefficient J ψ L y
  have hA : ContDiffOn ℝ ∞ A (f ⁻¹' ψ.target) := graphDiscChartCoefficient_contDiffOn J ψ L y
  have hvalues (x : W(P)) (hx : x ∈ U) (z : K) : V x z ∈ f ⁻¹' ψ.target :=
    hball (mem_ball_zero_iff.2 (hnorm x hx z))
  let R := L.trans (graphRealPairCoordinates F)
  have hRP : ∀ z ∈ discBoundary, ∀ v, R v ∈
      graphDiscPiPlanes (fun _ : Fin (Module.finrank ℝ F) ↦ roundDiscConstantPlanes) z ↔
        v ∈ (fun _ : ℂ ↦ P) z := by
    intro z hz v
    exact (graphRealPairCoordinates_real_iff F z (L v)).trans (hP v)
  have hRA : ∀ v i, R (A 0 v) i = Complex.I * R v i := by
    intro v i
    have hAv : L (A 0 v) = (-(L v).2, (L v).1) := by
      change L (L.symm (J.chartPushforward ψ.toOpenPartialHomeomorph
        (ψ y + L 0) (L v))) = _
      rw [L.apply_symm_apply, L.map_zero, add_zero, hJ]
      rfl
    change graphRealPairCoordinates F (L (A 0 v)) i = _
    rw [hAv]
    exact graphRealPairCoordinates_standard F (L v) i
  have hreg := graphDiscConstantDerivative_regular hq (fun _ : ℂ ↦ P) (A 0) R hRP hRA
  have hder := graphDiscCoefficientResidual_hasFDerivAt_zero
    (fun _ : ℂ ↦ P) V (ψ.open_target.preimage hf) hA hf₀
  let d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) (fun _ ↦ P) J
      (fun _ ↦ y) S (Module.finrank ℝ F) := by
    refine {
      U := U, core := core, map := m, frame := fun x z ↦ graphDiscChartFrame ψ L (m x z),
      residual := graphDiscCoefficientResidual (fun _ : ℂ ↦ P) V A,
      open_U := hU, zero_core := h0, core_subset := inter_subset_left, core_dense := hd,
      map_zero := ?_, tube := hT, boundary := ?_, core_smooth := hC,
      residual_smooth := graphDiscCoefficientResidual_contDiffOn (fun _ : ℂ ↦ P) V
        (ψ.open_target.preimage hf) hA hvalues,
      residual_zero := graphDiscCoefficientResidual_zero _ V A,
      residual_physical := ?_,
      linearization := graphDiscConstantDerivative (fun _ : ℂ ↦ P) (A 0),
      hasFDerivAt_zero := hder,
      fredholm := hreg.1, surjective := hreg.2.2,
      index_eq := by simpa only [Fintype.card_fin] using hreg.2.1
    }
    · funext z
      by_cases hz : z ∈ K
      · change m 0 (⟨z, hz⟩ : K) = y
        rw [hm, V.map_zero]
        change ψ.symm (ψ y + L (0 : E)) = y
        rw [map_zero, add_zero]
        exact ψ.left_inv hy
      · exact dite_eq_right hz
    · intro x hx w
      change m x (circleInclusion w : ℂ) ∈ S
      rw [hm x (circleInclusion w)]
      apply (hflat.symm_apply_mem_iff (hball (mem_ball_zero_iff.2 (hnorm x hx (circleInclusion w))))).2
      have hy₀ : (ψ y).2 = 0 := (hflat.apply_mem_iff hy).2 hS
      change (ψ y).2 + (L (V x (circleInclusion w))).2 = 0
      rw [hy₀, (hP _).2 (graphConstantDiscValue_mem_boundary e P hq x w), add_zero]
    · intro x hx
      obtain ⟨ξ, hξ, hraw⟩ := hcore x hx
      have hread (z : K) : V x z = ξ z := graphConstantDiscValue_represented e P hq x hξ hraw z
      have hcoord (z : ℂ) (hz : z ∈ closedDisc) :
          m x z ∈ ψ.source ∧ ψ (m x z) = ψ y + L (ξ z) := by
        have ht := hvalues x hx.1 ⟨z, hz⟩
        change f (V x ⟨z, hz⟩) ∈ ψ.target at ht
        rw [hm x ⟨z, hz⟩]
        exact ⟨ψ.map_target ht, (ψ.right_inv ht).trans (congrArg f (hread ⟨z, hz⟩))⟩
      have hR := graphDiscCoefficientResidual_ae_represented (fun _ : ℂ ↦ P) V
        hA.continuousOn x (hvalues x hx.1) ξ hraw hread
      have ho : ∀ᵐ z ∂μ, z ∈ openDisc := by
        unfold surfaceMeasure
        exact ae_restrict_mem isOpen_ball.measurableSet
      filter_upwards [hR, ho] with z hres hz
      exact hres.trans (graphDiscChart_physicalResidual J ψ L y (m x) ξ (hC x hx) hξ hcoord hz).symm
  obtain ⟨d', hsub, hmap, hframe, _, _⟩ :=
    exists_graphConstantDiscIntrinsicSection_attach e hq P J S y
      ψ.toOpenPartialHomeomorph hy hS hflat L hP A R hRP hRA
      (ψ.open_target.preimage hf) hA hf₀ d rfl
      (fun x hx z ↦ hvalues x hx z) (fun x _ z ↦ hm x z)
  refine ⟨d', ⟨{
    chart := ψ
    centre_source := hy
    linear := L
    horizontal := hP
    flat := hflat
    values := fun x hx z ↦ hvalues x (hsub hx) z
    map_eq := ?_
    frame_eq := ?_ }⟩⟩
  · intro x hx z
    rw [hmap]
    exact hm x z
  · intro x z
    rw [hframe, hmap]
    rfl



section TotallyReal

variable [FiniteDimensional ℝ E]
  {H' N : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- An actual smooth totally real embedding gives the whole nonlinear
constant-disc section on the literal embedded tangent image. -/
theorem exists_graphConstantDiscIntrinsicCoordinates_of_totallyReal (e : E ≃L[ℝ] C) (hq : 2 < q)
    (J : SmoothAlmostComplexStructure I M) (f : N → M)
    (hf : IsTotallyRealEmbedding I' I ∞ (J.toContMDiff ⊤).almostComplexStructureAt f) (p : N) :
    let P : Submodule ℝ E := (mfderiv I' I f p).range
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J
      (f p) (range f) (Module.finrank ℝ F),
      Nonempty (GraphConstantDiscIntrinsicCoordinates (F := F) e hq d) := by
  obtain ⟨χ, _, _, _, _, hp, _, hχ⟩ := hf.exists_adaptedChart (by simp) (by simp) p
  let ψ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞ :=
    { χ with contMDiffOn_toFun := hχ.contMDiffOn, contMDiffOn_invFun := hχ.contMDiffOn_symm }
  let L : E ≃L[ℝ] F × F :=
    (ψ.isLocalDiffeomorphAt I 𝓘(ℝ, F × F) ∞ hp).mfderivToContinuousLinearEquiv (by simp)
  have hL : L.toContinuousLinearMap = mfderiv I 𝓘(ℝ, F × F) ψ (f p) := rfl
  have hP : ∀ v ∈ (mfderiv I' I f p).range, (L v).2 = 0 := by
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

  have hPiff (v : E) : (L v).2 = 0 ↔ v ∈ (mfderiv I' I f p).range :=
    graphLinearRange_horizontal_iff F L (mfderiv I' I f p) (hf.mfderiv_injective p)
      (fun w ↦ hP _ ⟨w, rfl⟩) v
  have hJ : J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (f p)) =
      (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) := by
    have h := hχ.chartPushforward_of_snd_eq_zero (χ (f p)) (χ.map_source hp)
      ((hχ.isImage.apply_mem_iff hp).2 ⟨p, rfl⟩)
    have hψ : ψ.toOpenPartialHomeomorph = χ := by
      apply OpenPartialHomeomorph.ext
      · intro x
        rfl
      · intro x
        rfl
      · rfl
    rw [hψ]
    change J.chartPushforward χ (χ (f p)) = _
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using h
  exact exists_graphConstantDiscIntrinsicCoordinates_fromChart e (mfderiv I' I f p).range hq J
    (range f) (f p) ψ hp ⟨p, rfl⟩ hχ.isImage L hPiff hJ


/-- Choose one actual constant section together with both its retained
smooth physical coordinates and its intrinsic evaluation derivative.
The two conclusions refer to exactly the same residual, map, and kernel. -/
theorem exists_graphConstantDiscIntrinsicSection_of_totallyReal
    (e : E ≃L[ℝ] C) (hq : 2 < q)
    (J : SmoothAlmostComplexStructure I M) (f : N → M)
    (hf : IsTotallyRealEmbedding I' I ∞ (J.toContMDiff ⊤).almostComplexStructureAt f)
    (p : N) :
    let P : Submodule ℝ E := (mfderiv I' I f p).range
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J
      (f p) (range f) (Module.finrank ℝ F),
      Nonempty (GraphConstantDiscIntrinsicCoordinates (F := F) e hq d) ∧
      Nonempty (GraphDiscNativeEvaluation I' f d.U d.map d.linearization) := by
  obtain ⟨d, ⟨c⟩⟩ := exists_graphConstantDiscIntrinsicCoordinates_of_totallyReal e hq J f hf p
  exact ⟨d, ⟨c⟩, GraphConstantDiscIntrinsicCoordinates.nativeEvaluation e hq
    f hf.isSmoothEmbedding p d c⟩

end TotallyReal

end JainFirst.NativeInterface.V2
