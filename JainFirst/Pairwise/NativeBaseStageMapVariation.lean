module

public import JainFirst.Pairwise.NativeBaseStageProductFrame
public import JainFirst.Pairwise.NativeBaseStageManifoldAssembly
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Unconditional.PSS.NarySplitStrips
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart
import all JainFirst.Unconditional.PSS.NarySplitStrips

/-! Literal physical variations of the same normalized graph chart.
The derivative is the original actual finite-product manifold derivative. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer GraphCoefficients OrdinaryStageBase TrineReindex NativeInterface.V2
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance baseStageVariationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "READ" => vertexEndReadEquiv G φ
local notation "e" => vertexDartEquiv G φ


variable (r : V → ℝ) (hr : ∀ v, 0 < r v) (δ : ℝ)
    (planes : V → Bool → ℝ → Submodule ℝ Z)

local notation "Square" => (ChordInterval × ChordInterval)
local notation "X" => StripW1p δ (baseStripPlanes G φ planes) 4
local notation "X₀" v:max => StripW1p δ (planes v) 4
local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "L" => baseStripNormalizedSource G φ r hr δ planes 4
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- The native physical variation clause holds on the entire SAME
normalized core for every literal smooth represented source direction. -/
theorem baseNormalizedMap_hasMFDerivAt_variation
    (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (frame : ∀ v (x : X₀ v) (z : ℝ × ℝ), TangentSpace I₃ (stripMap (f v x) z) ≃L[ℝ] Z) (core : ∀ v, Set (X₀ v))
    (hVariation : ∀ v (b : X₀ v), b ∈ core v → ∀ (ξ : (ℝ × ℝ) → Z) (η : X₀ v),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip → η.val =ᵐ[μ] stripJet δ ξ →
      ∀ z ∈ Floer.closedStrip, HasMFDerivAt 𝓘(ℝ) I₃
        (fun t : ℝ ↦ stripMap (f v (b + t • η)) z) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame v b z).symm (ξ z))))
    (x : X) (hx : x ∈ baseStripNormalizedRegion G φ r hr δ planes 4 core)
    (ξ : (ℝ × ℝ) → W) (η : X) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hraw : η.val =ᵐ[μ] stripJet δ ξ) (z : ℝ × ℝ) (hz : z ∈ Floer.closedStrip) :
    HasMFDerivAt 𝓘(ℝ) Iₛ
      (fun t : ℝ ↦ stripMap (baseStripNormalizedMap G φ r hr δ planes 4 f (x + t • η)) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((baseStripNormalizedFrame G φ r hr δ planes 4 f frame x z).symm (ξ z))) := by
  let a : V → Z := fun v ↦ (frame v ((L) x v) z).symm ((A) (ξ z) v)
  have hlocal (v : V) : HasMFDerivAt 𝓘(ℝ) I₃
      (fun t : ℝ ↦ stripMap (f v ((L) x v + t • (L) η v)) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (a v)) := by
    exact hVariation v ((L) x v) (hx v (mem_univ v))
      (fun w ↦ (A) (ξ w) v) ((L) η v)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ Z) v).comp (A).toContinuousLinearMap).contDiff.comp_contDiffOn hξ)
      (baseStripNormalizedSource_raw G φ r hr δ planes 4 η hξ hraw v) z hz
  have h := hasMFDerivAt_baseAssembly G φ
    (fun v (t : ℝ) ↦ stripMap (f v ((L) x v + t • (L) η v)) z) a hlocal
  have he : (READ).symm a = (baseStripNormalizedFrame G φ r hr δ planes 4 f frame x z).symm (ξ z) := by
    apply (READ).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext v
    rw [baseNormalizedFrame_inverseRead]
  rw [he] at h
  have hf : (fun t : ℝ ↦ stripMap
      (baseStripNormalizedMap G φ r hr δ planes 4 f (x + t • η)) z) =
      (fun t : ℝ ↦ blockAssemble e (fun v ↦ toPi
        (stripMap (f v ((L) x v + t • (L) η v)) z))) := by
    funext t
    change blockAssemble e (fun v ↦ toPi (stripMap (f v ((L) (x + t • η) v)) z)) = _
    have hL : (L) (x + t • η) = (L) x + t • (L) η :=
      ((L).map_add x (t • η)).trans
        (congrArg (fun q ↦ (L) x + q) ((L).map_smul t η))
    rw [hL]
    rfl
  exact h.congr_of_eventuallyEq_abuse
    (Filter.Eventually.of_forall (fun t ↦ congrFun hf t))

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseNormalizedMap_hasMFDerivAt_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseNormalizedMap_hasMFDerivAt_variation
