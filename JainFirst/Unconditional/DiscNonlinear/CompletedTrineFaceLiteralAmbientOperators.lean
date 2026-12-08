module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralAmbientTube
public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceAmbientFeatureJet
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients

/-! The vertical derivative, Gram readout, and closed spatial jet of the exact same native
local-S fibre. There is no chosen replacement tubular map. -/
@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)

/-- Exact native vertical derivative and its Gram left inverse in the
literal physical ambient inclusion. This holds at either source edge. -/
theorem trineSpatial_literal_ambient_operators
    (f : C(ChordInterval × ChordInterval,TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f))
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E₃}
    (S : SpatialStripTube I₃ (M := TrineProduct) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube f T)
    (hf : ContMDiffOn 𝓘(ℝ,Pt) I₃ ∞ (stripMap f) closedStrip)
    (z : Pt) (hz : z ∈ closedStrip) (v : E₃)
    (hv : (trineSpatialResidualFeatureMap f T z,v) ∈ trineSpatialResidualDomain f) :
    let χ := trineSpatialResidualFeatureMap f T z
    let j : E₃ → (Fin 3 → Vec3) := fun w ↦ trineSpatialInclusion (S.tube (z,w))
    j = (fun w ↦ trineSpatialResidualAmbient f (χ,w)) ∧
      fderiv ℝ j v = fiberDerivative (trineSpatialResidualAmbient f) (χ,v) ∧
      (∀ w, trineSpatialResidualRead f (χ,v) (fderiv ℝ j v w) = w) ∧
      fderivWithin ℝ (fun q ↦ trineSpatialInclusion (S.tube (q,v))) closedStrip z =
        (trineSpatialResidualHorizontal f (χ,v)).comp
          (fderivWithin ℝ (trineSpatialResidualFeatureMap f T) closedStrip z) := by
  let χ := trineSpatialResidualFeatureMap f T z
  let j : E₃ → (Fin 3 → Vec3) := fun w ↦ trineSpatialInclusion (S.tube (z,w))
  have hEq : j = (fun w ↦ trineSpatialResidualAmbient f (χ,w)) :=
    funext fun w ↦ (trineSpatial_literal_ambient_tube f T S hTube z w).symm
  have hD : fderiv ℝ j v = fiberDerivative (trineSpatialResidualAmbient f) (χ,v) := by
    rw [hEq]
    exact (hasFDerivAt_fiberDerivative (trineSpatialResidualAmbient f)
      ((contDiff_trineSpatialResidualAmbient f).differentiable (by simp) (χ,v))).fderiv
  have hGram (w : E₃) : trineSpatialResidualRead f (χ,v) (fderiv ℝ j v w) = w := by
    rw [hD]
    exact trineSpatialResidualRead_apply f (χ,v) hv w
  have hFixed : (fun q : Pt ↦ trineSpatialInclusion (S.tube (q,v))) =
      (fun q ↦ trineSpatialResidualAmbient f (trineSpatialResidualFeatureMap f T q,v)) :=
    funext fun q ↦ (trineSpatial_literal_ambient_tube f T S hTube q v).symm
  refine ⟨hEq,hD,hGram,?_⟩
  rw [hFixed]
  exact trineSpatial_heldFixed_ambientFeature_fderivWithin f T hf z hz v

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_literal_ambient_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_literal_ambient_operators
