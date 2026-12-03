module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedMapLine
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeVariation
public import JainFirst.Floer.RoundDiscProductEquatorVariation
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts
import all JainFirst.Floer.RoundDiscProductEquatorVariation

/-! Read the three actual closed-source state derivatives directly in their
physical sphere frames, before regrouping them as one indexed derivative. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "K" => closedDisc
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "c" => roundDiscEquatorNativeMap
local notation "fm" => roundTorusMovingHemisphereDiscNativeFrame
local notation "fc" => roundDiscEquatorNativeFrame
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap

theorem roundTorusMovingHemisphereDiscIndexedScalarVariation (hq : 2 < q) (a : Fin 3 → Circle)
    {x : U} (hx : x ∈ roundTorusMovingHemisphereDiscIndexedAmbientRegion hq)
    (v : U) {ξ : ℂ → E} (hξ : ContDiffOn ℝ ∞ ξ K) (hv : (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ)
    (z : K) :
    let Y : ℝ → Fin 3 → UnitSphere := fun s ↦ u hq a (x + s • v) z
    let V : E := (roundTorusMovingHemisphereDiscIndexedFrame hq a x z).symm (ξ z)
    let D (j : Fin 3) : ℝ →L[ℝ] F := (1 : ℝ →L[ℝ] ℝ).smulRight (V j)
    HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s ↦ Y s 0) 0 (D 0) ∧
      HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s ↦ Y s 1) 0 (D 1) ∧
      HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun s ↦ Y s 2) 0 (D 2) := by
  dsimp only
  obtain ⟨h₀, h₁, h₂⟩ := roundTorusMovingHemisphereDiscIndexedDomainEquiv_represented v hξ hv
  have hξ' (j : Fin 3) : ContDiffOn ℝ ∞ (fun w ↦ ξ w j) K :=
    (ContinuousLinearMap.proj j : E →L[ℝ] F).contDiff.comp_contDiffOn hξ
  let c₀ := fun s : ℝ ↦ m hq (a 0) ((G x).1 + s • (G v).1) z
  let c₁ := fun s : ℝ ↦ c hq (a 1) ((G x).2.1 + s • (G v).2.1) z
  let c₂ := fun s : ℝ ↦ c hq (a 2) ((G x).2.2 + s • (G v).2.2) z
  let v₀ : F := (fm hq (a 0) (G x).1 z).symm (ξ z 0)
  let v₁ : F := (fc hq (a 1) (G x).2.1 z).symm (ξ z 1)
  let v₂ : F := (fc hq (a 2) (G x).2.2 z).symm (ξ z 2)
  let V : E := (roundTorusMovingHemisphereDiscIndexedFrame hq a x z).symm (ξ z)
  have he : V = ![v₀, v₁, v₂] := roundTorusMovingHemisphereDiscIndexedFrame_symm_apply hq a x z (ξ z)
  let B : F → (ℝ →L[ℝ] F) := (1 : ℝ →L[ℝ] ℝ).smulRight
  let Y : ℝ → Fin 3 → UnitSphere := fun s ↦ u hq a (x + s • v) z
  have ep (s : ℝ) : Y s = ![c₀ s, c₁ s, c₂ s] := roundTorusMovingHemisphereDiscIndexedMap_line hq a x v z s
  refine ⟨?_, ?_, ?_⟩
  · have hA : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c₀ 0 (B v₀) :=
      roundTorusMovingHemisphereDiscNativeVariation hq (a 0) hx.1 (G v).1 (hξ' 0) h₀ z
    have dv : V 0 = v₀ := congrFun he 0
    have de : (fun s : ℝ ↦ Y s 0) =ᶠ[𝓝 (0 : ℝ)] c₀ :=
      Filter.Eventually.of_forall fun s ↦ congrFun (ep s) 0
    exact (hA.congr_mfderiv (congrArg B dv.symm)).congr_of_eventuallyEq de
  · have hB : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c₁ 0 (B v₁) :=
      roundDiscEquatorNativeVariation hq (a 1) hx.2.1 (G v).2.1 (hξ' 1) h₁ z
    have dv : V 1 = v₁ := congrFun he 1
    have de : (fun s : ℝ ↦ Y s 1) =ᶠ[𝓝 (0 : ℝ)] c₁ :=
      Filter.Eventually.of_forall fun s ↦ congrFun (ep s) 1
    exact (hB.congr_mfderiv (congrArg B dv.symm)).congr_of_eventuallyEq de
  · have hC : HasMFDerivAt 𝓘(ℝ) (𝓡 2) c₂ 0 (B v₂) :=
      roundDiscEquatorNativeVariation hq (a 2) hx.2.2 (G v).2.2 (hξ' 2) h₂ z
    have dv : V 2 = v₂ := congrFun he 2
    have de : (fun s : ℝ ↦ Y s 2) =ᶠ[𝓝 (0 : ℝ)] c₂ :=
      Filter.Eventually.of_forall fun s ↦ congrFun (ep s) 2
    exact (hC.congr_mfderiv (congrArg B dv.symm)).congr_of_eventuallyEq de

end JainFirst.NativeInterface.V2
