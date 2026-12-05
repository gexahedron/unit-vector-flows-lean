module

public import JainFirst.Pairwise.OrdinaryStageBaseNormalizedResidual
import all JainFirst.NativeInterface.V2.Strips

/-! Physical directional variation in the normalized product chart. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
open JainFirst.Unconditional.PSS TrineReindex NativeTorusWeights TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable (r : V → ℝ) (hr : ∀ v, 0 < r v)
  (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "READ" => vertexEndReadEquiv G φ
local notation "X" => StripW1p δ (baseStripPlanes G φ P) p
local notation "X₀" v:max => StripW1p δ (P v) p
local notation "SRC" => baseStripNormalizedSource G φ r hr δ P p

local notation "Iπ" => sphereProductModel (Fin 3)

private theorem hasMFDerivAt_trineCoordinate (i : Fin 3) (q : TrineProduct) :
    HasMFDerivAt I₃ (𝓡 2) (fun x ↦ toPi x i) q
      ((ContinuousLinearMap.proj i).comp (mfderiv I₃ Iπ toPi q)) := by
  exact (TauCeti.hasMFDerivAt_apply (I := fun _ : Fin 3 ↦ 𝓡 2) i (toPi q)).comp q
    (coordinateDiffeomorph.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt

/-- The state-direction derivative of the actual graph strip is the inverse
of its physical normalized frame, on the full closed strip. -/
theorem baseStripNormalizedFrame_directional
    (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (F : ∀ v (x : X₀ v) (z : ℝ × ℝ), TangentSpace I₃ (stripMap (f v x) z) ≃L[ℝ] Z)
    (b v : X) (ξ : ℝ × ℝ → W)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hv : (v.val : ℝ × ℝ → W × W × W) =ᵐ[μ] stripJet δ ξ)
    (z : ℝ × ℝ)
    (h : ∀ a (η : ℝ × ℝ → Z) (u : X₀ a),
      ContDiffOn ℝ ∞ η Floer.closedStrip →
      (u.val : ℝ × ℝ → Z × Z × Z) =ᵐ[μ] stripJet δ η →
      HasMFDerivAt 𝓘(ℝ) I₃ (fun t : ℝ ↦ stripMap (f a ((SRC) b a + t • u)) z) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((F a ((SRC) b a) z).symm (η z)))) :
    HasMFDerivAt 𝓘(ℝ) Iₛ
      (fun t : ℝ ↦ stripMap (baseStripNormalizedMap G φ r hr δ P p f (b + t • v)) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((baseStripNormalizedFrame G φ r hr δ P p f F b z).symm (ξ z))) := by
  let R : W ≃L[ℝ] (V → Z) := READ
  let Zs : V → Z := fun a ↦ (F a ((SRC) b a) z).symm ((A) (ξ z) a)
  let d : W := R.symm Zs
  have hd : (baseStripNormalizedFrame G φ r hr δ P p f F b z).symm (ξ z) = d := rfl
  rw [hd]
  refine (TauCeti.hasMFDerivAt_pi (I := fun _ : Dart E ↦ 𝓡 2)
    (f' := fun i ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (d i)) ?_).congr_mfderiv ?_
  swap
  · apply ContinuousLinearMap.ext
    intro t
    rfl
  intro i
  obtain ⟨⟨a,j⟩,rfl⟩ := (e).surjective i
  let q := fun t : ℝ ↦ stripMap (f a ((SRC) b a + t • (SRC) v a)) z
  have hq : HasMFDerivAt 𝓘(ℝ) I₃ q 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Zs a)) :=
    h a (fun w ↦ (A) (ξ w) a) ((SRC) v a)
      (((ContinuousLinearMap.proj a).comp (A).toContinuousLinearMap).contDiff.comp_contDiffOn hξ)
      (baseStripNormalizedSource_raw G φ r hr δ P p v hξ hv a)
  have he : (fun t : ℝ ↦ stripMap (baseStripNormalizedMap G φ r hr δ P p f (b + t • v)) z
      (e ⟨a,j⟩)) = fun t ↦ toPi (q t) j := by
    funext t
    change toPi (stripMap (f ((e).symm (e ⟨a,j⟩)).1
      ((SRC) (b + t • v) ((e).symm (e ⟨a,j⟩)).1)) z) ((e).symm (e ⟨a,j⟩)).2 = _
    have heidx := (e).symm_apply_apply ⟨a,j⟩
    rw [heidx, map_add, map_smul]
    rfl
  rw [he]
  refine ((hasMFDerivAt_trineCoordinate j (q 0)).comp 0 hq).congr_mfderiv ?_
  have hREAD : vertexEndRead G φ a d = Zs a := by
    rw [← vertexEndReadEquiv_apply, show vertexEndReadEquiv G φ d = Zs from R.apply_symm_apply _]
  apply ContinuousLinearMap.ext
  intro t
  change (mfderiv I₃ Iπ toPi (q 0) ((show ℝ from t) • Zs a)) j = ((show ℝ from t) • d) (e ⟨a,j⟩)
  rw [toPi_derivative, ← hREAD, vertexEndRead_apply]
  fin_cases j <;> rfl

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_directional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame_directional
