module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFredholm
public import JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Floer.RoundDiscNativeSmoothCore
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarNative
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarFredholm
import all JainFirst.NativeInterface.V2.Tube

/-! The genuine physical compact-disc tube for the moving spherical factor,
in the original real tangent model and the native boundary graph. -/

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

/-- In the actual geometric model the line is the preimage of the literal twist-two line. -/
def roundTorusMovingHemisphereDiscNativePlanes (z : ℂ) : Submodule ℝ F :=
  (roundTorusMovingHemisphereDiscScalarPlanes z).comap roundDiscEquatorModelLinear.toLinearMap

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The original round sphere completion, not a separately postulated graph. -/
abbrev RoundTorusMovingHemisphereDiscNativeGraph :=
  RealCompactDiscW1p (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscNativePlanes

local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "e" => roundDiscEquatorModelLinear

/-- Translate all three true physical raw slots by the oriented real coordinate. -/
def roundTorusMovingHemisphereDiscNativeEquiv : W ≃L[ℝ]
    CompactDiscW1p (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscScalarPlanes :=
  realCompactDiscJetEquiv e (fun _ _ _ ↦ Iff.rfl)

local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)

/-- The continuous native value extension in the original tangent model. -/
def roundTorusMovingHemisphereDiscNativeValue (hq : 2 < q) : W →L[ℝ] C(K, F) :=
  ((e).symm.toContinuousLinearMap.compLeftContinuous ℝ K).comp
    ((roundTorusMovingHemisphereDiscScalarValue hq).comp (G).toContinuousLinearMap)

theorem roundTorusMovingHemisphereDiscNativeValue_complex (hq : 2 < q) (x : W) (z : K) :
    e (roundTorusMovingHemisphereDiscNativeValue hq x z) = roundTorusMovingHemisphereDiscScalarValue hq (G x) z :=
  (e).apply_symm_apply _

/-- The actual tube on a finite open fibre, along the moving round sphere map. -/
def roundTorusMovingHemisphereDiscNativeTube (a : Circle) : (Fin 0 → ℝ) × ℂ × F → UnitSphere :=
  fun v ↦ roundTorusMovingHemisphereDiscPhysicalFibre a v.2.1 v.2.2

/-- The entire map in the finite-chart neighbourhood of the constant solution. -/
def roundTorusMovingHemisphereDiscNativeMap (hq : 2 < q) (a : Circle) (x : W) (z : ℂ) : UnitSphere := by
  classical
  exact if h : z ∈ K then roundTorusMovingHemisphereDiscNativeTube a (0, z, roundTorusMovingHemisphereDiscNativeValue hq x ⟨z, h⟩)
    else roundTorusMovingHemisphereDiscSpherePoint ((a : ℂ) * z)

/-- A fixed open native neighbourhood cut by the actual Morrey supremum bound. -/
def roundTorusMovingHemisphereDiscNativeRegion (hq : 2 < q) : Set W :=
  (roundTorusMovingHemisphereDiscNativeValue hq) ⁻¹' ball 0 (1 / 2 : ℝ)

/-- The smooth represented core restricted to the same actual chart region. -/
def roundTorusMovingHemisphereDiscNativeCore (hq : 2 < q) : Set W :=
  roundTorusMovingHemisphereDiscNativeRegion hq ∩ G ⁻¹' roundDiscNativeSmoothCore roundTorusMovingHemisphereDiscScalarPlanes

private theorem roundDiscEquatorModelLinear_norm (v : F) : ‖e v‖ = ‖v‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v

/-- The tube places the entire actual moving reference disc at zero. -/
theorem roundTorusMovingHemisphereDiscNativeMap_zero (hq : 2 < q) (a : Circle) :
    roundTorusMovingHemisphereDiscNativeMap hq a 0 =
      fun z ↦ roundTorusMovingHemisphereDiscSpherePoint ((a : ℂ) * z) := by
  funext z
  by_cases hz : z ∈ K
  · rw [roundTorusMovingHemisphereDiscNativeMap, dite_eq_left hz,
      (roundTorusMovingHemisphereDiscNativeValue hq).map_zero, ContinuousMap.zero_apply]
    change roundTorusMovingHemisphereDiscSpherePoint
      (roundTorusMovingHemisphereDiscCoordinate a z (e 0)) = _
    rw [(e).map_zero, roundTorusMovingHemisphereDiscCoordinate_zero]
  · simp [roundTorusMovingHemisphereDiscNativeMap, hz]

/-- Every genuine finite state is the actual moving sphere tube on the closed source. -/
theorem roundTorusMovingHemisphereDiscNativeMap_apply (hq : 2 < q) (a : Circle)
    (x : W) (z : K) :
    roundTorusMovingHemisphereDiscNativeMap hq a x z =
      roundTorusMovingHemisphereDiscPhysicalFibre a z (roundTorusMovingHemisphereDiscNativeValue hq x z) := by
  rw [roundTorusMovingHemisphereDiscNativeMap, dite_eq_left z.property]
  rfl

/-- Literal pointwise trace from the genuine weak compatibility. -/
theorem roundTorusMovingHemisphereDiscNativeValue_boundary (hq : 2 < q)
    (x : W) (w : Circle) :
    e (roundTorusMovingHemisphereDiscNativeValue hq x (circleInclusion w)) ∈ rotatingLine 2 w := by
  rw [roundTorusMovingHemisphereDiscNativeValue_complex]
  let y := roundTorusMovingHemisphereDiscScalarWeakL hq (G x)
  exact (mem_boundarySubmodule hq id (rotatingLine 2)).1 y.property w

/-- The actual moving sphere map supplies a true compact-source native
tube, with its exact real fibre and dense genuine smooth coordinates. -/
theorem roundTorusMovingHemisphereDiscNative_tubularRealization (hq : 2 < q) (a : Circle) :
    IsOpen (roundTorusMovingHemisphereDiscNativeRegion hq) ∧ (0 : W) ∈ roundTorusMovingHemisphereDiscNativeCore hq ∧
      roundTorusMovingHemisphereDiscNativeCore hq ⊆ roundTorusMovingHemisphereDiscNativeRegion hq ∧
      roundTorusMovingHemisphereDiscNativeRegion hq ⊆ closure (roundTorusMovingHemisphereDiscNativeCore hq) ∧
      TubularChartRealization (I := 𝓡 2) closedDisc μ (q : ℝ≥0∞) jet
        (ContinuousLinearMap.id ℝ W) (RealCompactDiscW1p (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscNativePlanes).subtypeL
        (fun _ ↦ (0 : Fin 0 → ℝ)) (roundTorusMovingHemisphereDiscNativeRegion hq) (roundTorusMovingHemisphereDiscNativeCore hq)
        (roundTorusMovingHemisphereDiscNativeMap hq a) := by
  let V := roundTorusMovingHemisphereDiscNativeValue hq
  let U := roundTorusMovingHemisphereDiscNativeRegion hq
  let C := roundTorusMovingHemisphereDiscNativeCore hq
  have hU : IsOpen U := isOpen_ball.preimage V.continuous
  have h0 : (0 : W) ∈ U := by
    change V 0 ∈ ball 0 (1 / 2 : ℝ)
    rw [V.map_zero]
    exact mem_ball_self (by norm_num)
  have hd := (dense_roundDiscNativeSmoothCore (p := (q : ℝ≥0∞)) roundTorusMovingHemisphereDiscScalarPlanes).preimage
    (G).toHomeomorph.isOpenMap
  refine ⟨hU, ⟨h0, ?_⟩, inter_subset_left, hd.open_subset_closure_inter hU,
    V, roundTorusMovingHemisphereDiscNativeTube a, 1 / 2, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · change G 0 ∈ roundDiscNativeSmoothCore roundTorusMovingHemisphereDiscScalarPlanes
    rw [(G).map_zero]
    exact zero_mem_roundDiscNativeSmoothCore _
  · intro ξ x hξ hx z
    have h := compactDiscRawSlotMapLp_represented (e).toContinuousLinearMap x.val hξ hx
    have hv : (G x).val = compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val :=
      realCompactDiscJetEquiv_val _ _ x
    rw [← hv] at h
    apply (e).injective
    rw [roundTorusMovingHemisphereDiscNativeValue_complex]
    exact representativeL_compactDiscWeakL_of_represented _ hq (G x) (e ∘ ξ)
      ((e).continuous.comp_continuousOn hξ.continuousOn) h z
  · intro x hx
    obtain ⟨ξ, hξ, hraw⟩ := hx.2
    have h := compactDiscRawSlotMapLp_represented (e).symm.toContinuousLinearMap (G x).val hξ hraw
    have hv : (G x).val = compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val :=
      realCompactDiscJetEquiv_val _ _ x
    rw [hv, compactDiscRawSlotMapLp_symm_left] at h
    exact ⟨(e).symm ∘ ξ, (e).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ, h⟩
  · have hC : ContDiff ℝ ∞ (fun w : (Fin 0 → ℝ) × ℂ × F ↦ (w.2.1, e w.2.2)) :=
      contDiff_snd.fst.prodMk ((e).toContinuousLinearMap.contDiff.comp contDiff_snd.snd)
    let X : Set ((Fin 0 → ℝ) × ℂ × F) := {w | ‖w.2.2‖ < 1 / 2}
    have hD := (contDiffOn_roundTorusMovingHemisphereDiscCoordinate a).comp
      (show ContDiffOn ℝ ∞ (fun w : (Fin 0 → ℝ) × ℂ × F ↦ (w.2.1, e w.2.2)) X from hC.contDiffOn)
      (fun w hw ↦ by
        change ‖e w.2.2‖ < 1
        rw [roundDiscEquatorModelLinear_norm]
        exact (show ‖w.2.2‖ < 1 / 2 from hw).trans (by norm_num))
    have hS : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ roundTorusMovingHemisphereDiscSpherePoint
        (univ : Set ℂ) := contMDiff_roundTorusMovingHemisphereDiscSpherePoint.contMDiffOn
    have hT : ContMDiffOn 𝓘(ℝ, (Fin 0 → ℝ) × ℂ × F) (𝓡 2) ∞
        (roundTorusMovingHemisphereDiscNativeTube a) X :=
      hS.comp hD.contMDiffOn (fun _ _ ↦ mem_univ _)
    exact hT.mono (fun _ hw ↦ hw.2.2)
  · intro x hx z
    refine ⟨(ContinuousMap.norm_coe_le_norm (V x) z).trans_lt (mem_ball_zero_iff.1 hx), ?_⟩
    change roundTorusMovingHemisphereDiscNativeMap hq a x z = roundTorusMovingHemisphereDiscNativeTube a (0, z, V x z)
    simp [roundTorusMovingHemisphereDiscNativeMap, z.property, V]
  · intro x hx z hz v hv w hw he
    apply (e).injective
    apply roundTorusMovingHemisphereDiscCoordinate_injOn a z
      (show ‖e v‖ < 1 by rw [roundDiscEquatorModelLinear_norm]; exact
        (mem_ball_zero_iff.1 hv).trans (by norm_num))
      (show ‖e w‖ < 1 by rw [roundDiscEquatorModelLinear_norm]; exact
        (mem_ball_zero_iff.1 hw).trans (by norm_num))
    unfold roundTorusMovingHemisphereDiscNativeTube roundTorusMovingHemisphereDiscPhysicalFibre at he
    exact injective_roundTorusMovingHemisphereDiscSpherePoint he

end JainFirst.NativeInterface.V2
