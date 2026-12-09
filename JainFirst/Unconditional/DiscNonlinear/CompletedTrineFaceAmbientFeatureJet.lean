module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Analysis.HeldFixedProdChainRule

/-! Held-fixed first jet of the actual finite trine ambient expression on
the original closed strip, before reading it as a literal native tube. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)

theorem trineSpatial_heldFixed_ambientFeature_fderivWithin
    (f : C(Square,TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (hf : ContMDiffOn 𝓘(ℝ,Point) I₃ ∞ (stripMap f) closedStrip)
    (z : Point) (hz : z ∈ closedStrip) (v : Fibre) :
    fderivWithin ℝ (fun w : Point ↦ trineSpatialResidualAmbient f
      (trineSpatialResidualFeatureMap f T w,v)) closedStrip z =
      ((fderiv ℝ (trineSpatialResidualAmbient f) (trineSpatialResidualFeatureMap f T z,v)).comp
        (ContinuousLinearMap.inl ℝ TrineSpatialFeatures Fibre)).comp
        (fderivWithin ℝ (trineSpatialResidualFeatureMap f T) closedStrip z) := by
  let χ := trineSpatialResidualFeatureMap f T
  have hDχ : DifferentiableWithinAt ℝ χ closedStrip z :=
    (contDiffOn_trineSpatialResidualFeatureMap f T hf).differentiableOn (by simp) z hz
  have hF : DifferentiableAt ℝ (trineSpatialResidualAmbient f) (χ z,v) :=
    (contDiff_trineSpatialResidualAmbient f).differentiable (by simp) (χ z,v)
  have hs : UniqueDiffOn ℝ closedStrip := by
    have h : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext fun z ↦ by simp
    rw [h]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  exact JainFirst.Analysis.fderivWithin_heldFixed_prod_comp
    (f := χ) (F := trineSpatialResidualAmbient f) v hDχ hF (hs z hz)

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatial_heldFixed_ambientFeature_fderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatial_heldFixed_ambientFeature_fderivWithin
