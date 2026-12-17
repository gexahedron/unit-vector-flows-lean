module

public import JainFirst.Floer.RoundDiscProductEquatorCoordinates
public import JainFirst.Floer.RoundDiscProductConstantFredholm
public import JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Floer.RoundDiscProductConstantFredholm
import all JainFirst.Floer.RoundDiscProductEquatorCoordinates
import all JainFirst.NativeInterface.V2.Tube

/-! Native tube on the genuine constant Clifford equator factor. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 140000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

/-- The round sphere's actual real model, in oriented complex coordinates. -/
def roundDiscEquatorModelLinear : F ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- In the actual geometric model the constant line is the preimage of the real line. -/
def roundDiscEquatorNativePlanes (z : ℂ) : Submodule ℝ F :=
  (roundDiscConstantPlanes z).comap roundDiscEquatorModelLinear.toLinearMap

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The original round sphere completion, not a separately postulated graph. -/
abbrev RoundDiscEquatorNativeGraph :=
  RealCompactDiscW1p (p := (q : ℝ≥0∞)) roundDiscEquatorNativePlanes

local notation "W" => RoundDiscEquatorNativeGraph (q := q)
local notation "e" => roundDiscEquatorModelLinear

/-- Translate all three true physical raw slots by the oriented real coordinate. -/
def roundDiscEquatorNativeEquiv : W ≃L[ℝ]
    CompactDiscW1p (p := (q : ℝ≥0∞)) roundDiscConstantPlanes :=
  realCompactDiscJetEquiv e (fun _ _ _ ↦ Iff.rfl)

local notation "G" => roundDiscEquatorNativeEquiv (q := q)

/-- The continuous native value extension in the original tangent model. -/
def roundDiscEquatorNativeValue (hq : 2 < q) : W →L[ℝ] C(K, F) :=
  ((e).symm.toContinuousLinearMap.compLeftContinuous ℝ K).comp
    ((roundDiscConstantValue hq).comp (G).toContinuousLinearMap)

theorem roundDiscEquatorNativeValue_complex (hq : 2 < q) (x : W) (z : K) :
    e (roundDiscEquatorNativeValue hq x z) = roundDiscConstantValue hq (G x) z :=
  (e).apply_symm_apply _

/-- The actual tube on a finite open fibre. The source variable is unused
precisely because the base round disc is constant. -/
def roundDiscEquatorNativeTube (a : Circle) : (Fin 0 → ℝ) × ℂ × F → UnitSphere :=
  fun v ↦ (roundDiscEquatorCoordinate a).symm (e v.2.2)

/-- The entire map in the finite-chart neighbourhood of the constant solution. -/
def roundDiscEquatorNativeMap (hq : 2 < q) (a : Circle) (x : W) (z : ℂ) : UnitSphere := by
  classical
  exact if h : z ∈ K then roundDiscEquatorNativeTube a (0, z, roundDiscEquatorNativeValue hq x ⟨z, h⟩)
    else (roundDiscSphereEquatorPoint a).val

/-- A fixed open native neighbourhood cut by the actual Morrey supremum bound. -/
def roundDiscEquatorNativeRegion (hq : 2 < q) : Set W :=
  (roundDiscEquatorNativeValue hq) ⁻¹' ball 0 (1 / 2 : ℝ)

/-- The smooth represented core restricted to the same actual chart region. -/
def roundDiscEquatorNativeCore (hq : 2 < q) : Set W :=
  roundDiscEquatorNativeRegion hq ∩ G ⁻¹' roundDiscNativeSmoothCore roundDiscConstantPlanes

private theorem roundDiscEquatorModelLinear_norm (v : F) : ‖e v‖ = ‖v‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v

theorem roundDiscEquatorCoordinate_target_halfBall (a : Circle) (v : F) (hv : ‖v‖ < 1 / 2) :
    e v ∈ (roundDiscEquatorCoordinate a).target := by
  apply (roundDiscEquatorCoordinate_target a (e v)).2
  intro h
  have h' : e v = -Complex.I := by linear_combination h
  have hv' : ‖v‖ = 1 := by rw [← roundDiscEquatorModelLinear_norm v, h', norm_neg, Complex.norm_I]
  linarith

theorem roundDiscEquatorNativeMap_zero (hq : 2 < q) (a : Circle) :
    roundDiscEquatorNativeMap hq a 0 = fun _ ↦ (roundDiscSphereEquatorPoint a).val := by
  funext z
  by_cases hz : z ∈ K
  · rw [roundDiscEquatorNativeMap, dite_eq_left hz, (roundDiscEquatorNativeValue hq).map_zero]
    change (roundDiscEquatorCoordinate a).symm (e 0) = _
    rw [(e).map_zero, roundDiscEquatorCoordinate_symm_zero]
  · simp [roundDiscEquatorNativeMap, hz]

/-- The actual constant sphere map supplies a true compact-source native
tube, with its exact real fibre and dense genuine smooth coordinates. -/
theorem roundDiscEquatorNative_tubularRealization (hq : 2 < q) (a : Circle) :
    IsOpen (roundDiscEquatorNativeRegion hq) ∧ (0 : W) ∈ roundDiscEquatorNativeCore hq ∧
      roundDiscEquatorNativeCore hq ⊆ roundDiscEquatorNativeRegion hq ∧
      roundDiscEquatorNativeRegion hq ⊆ closure (roundDiscEquatorNativeCore hq) ∧
      TubularChartRealization (I := 𝓡 2) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ W) (RealCompactDiscW1p (p := (q : ℝ≥0∞)) roundDiscEquatorNativePlanes).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) (roundDiscEquatorNativeRegion hq) (roundDiscEquatorNativeCore hq)
        (roundDiscEquatorNativeMap hq a) := by
  let V := roundDiscEquatorNativeValue hq
  let U := roundDiscEquatorNativeRegion hq
  let C := roundDiscEquatorNativeCore hq
  let ψ := roundDiscEquatorCoordinate a
  have hU : IsOpen U := isOpen_ball.preimage V.continuous
  have h0 : (0 : W) ∈ U := by
    change V 0 ∈ ball 0 (1 / 2 : ℝ)
    rw [V.map_zero]
    exact mem_ball_self (by norm_num)
  have hd := (dense_roundDiscNativeSmoothCore (p := (q : ℝ≥0∞)) roundDiscConstantPlanes).preimage
    (G).toHomeomorph.isOpenMap
  refine ⟨hU, ⟨h0, ?_⟩, inter_subset_left, hd.open_subset_closure_inter hU,
    V, roundDiscEquatorNativeTube a, 1 / 2, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · change G 0 ∈ roundDiscNativeSmoothCore roundDiscConstantPlanes
    rw [(G).map_zero]
    exact zero_mem_roundDiscNativeSmoothCore _
  · intro ξ x hξ hx z
    have h := compactDiscRawSlotMapLp_represented (e).toContinuousLinearMap x.val hξ hx
    have hv : (G x).val = compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val :=
      realCompactDiscJetEquiv_val _ _ x
    rw [← hv] at h
    apply (e).injective
    rw [roundDiscEquatorNativeValue_complex]
    exact representativeL_compactDiscWeakL_of_represented _ hq (G x) (e ∘ ξ)
      ((e).continuous.comp_continuousOn hξ.continuousOn) h z
  · intro x hx
    obtain ⟨ξ, hξ, hraw⟩ := hx.2
    have h := compactDiscRawSlotMapLp_represented (e).symm.toContinuousLinearMap (G x).val hξ hraw
    have hv : (G x).val = compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val :=
      realCompactDiscJetEquiv_val _ _ x
    rw [hv, compactDiscRawSlotMapLp_symm_left] at h
    exact ⟨(e).symm ∘ ξ, (e).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ, h⟩
  · have hC : ContDiff ℝ ∞ (fun w : (Fin 0 → ℝ) × ℂ × F ↦ e w.2.2) :=
      (e).toContinuousLinearMap.contDiff.comp contDiff_snd.snd
    exact ψ.symm.contMDiffOn.comp hC.contMDiff.contMDiffOn (fun w hw ↦
      roundDiscEquatorCoordinate_target_halfBall a w.2.2 hw.2.2)
  · intro x hx z
    refine ⟨(ContinuousMap.norm_coe_le_norm (V x) z).trans_lt (mem_ball_zero_iff.1 hx), ?_⟩
    change roundDiscEquatorNativeMap hq a x z = roundDiscEquatorNativeTube a (0, z, V x z)
    simp [roundDiscEquatorNativeMap, z.property, V]
  · intro x hx z hz v hv w hw he
    apply (e).injective
    exact ψ.symm.toOpenPartialHomeomorph.injOn
      (roundDiscEquatorCoordinate_target_halfBall a v (mem_ball_zero_iff.1 hv))
      (roundDiscEquatorCoordinate_target_halfBall a w (mem_ball_zero_iff.1 hw)) he

end JainFirst.NativeInterface.V2
