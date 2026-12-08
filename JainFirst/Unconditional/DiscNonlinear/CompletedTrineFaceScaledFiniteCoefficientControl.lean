module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledCoefficients
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformFibreCore
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-! One finite fibre Lipschitz constant for the literal conformal
trine coefficients, at a fixed original full datum and physical
midpoint. This estimates the coefficient part of the nonlinear
remainder without assuming a scale-uniform source embedding. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => TrineArcFibre
local notation "Z" => TrineSpatialFeatures
local notation "Bkg" => (ℝ × TrineSpatialJetFeatures)
local notation "m" => (stripTransportMidpoint,stripTransportMidpoint)

theorem scaledTrineFaceCoefficients_eq_of_midpoint
    (D : StripData trineProductForm) (f g : C(Square,TrineProduct)) (h : f m = g m) :
    scaledTrineFacePrincipal f D = scaledTrineFacePrincipal g D ∧
      scaledTrineFaceZeroth f D = scaledTrineFaceZeroth g D := by
  have hA : trineSpatialResidualAmbient f = trineSpatialResidualAmbient g := by
    funext p
    unfold trineSpatialResidualAmbient
    rw [trineSpatialAmbientFeature_eq_of_midpoint f g h]
  constructor
  · unfold scaledTrineFacePrincipal trineSpatialResidualPrincipal trineSpatialResidualRead
    rw [hA]
  · unfold scaledTrineFaceZeroth trineSpatialResidualZeroth trineSpatialResidualRead
      trineSpatialResidualHorizontal
    rw [hA]

/-- The parameter ball controls only the two genuinely scaled finite
background jets, not jets of a scalar multiple of the map. The bounds
hold before choosing any native row with the same physical midpoint. -/
theorem exists_scaledTrineFace_fibre_lipschitz_of_midpoint
    (D : StripData trineProductForm) (f₀ : C(Square,TrineProduct))
    {K U : Set Z} {r A : ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hr : 0 < r) (hDom : U ×ˢ ball (0 : Fibre) r ⊆ trineSpatialResidualDomain f₀) :
    ∃ L ≥ (0 : ℝ), ∀ (f : C(Square,TrineProduct)), f m = f₀ m →
      ∀ (a : ℝ) (q dₛ dₜ : Z), a ∈ Icc (0:ℝ) 1 → q ∈ K → ‖dₛ‖ ≤ A → ‖dₜ‖ ≤ A →
      ∀ x y : Fibre, x ∈ ball 0 (r/2) → y ∈ ball 0 (r/2) →
        ‖scaledTrineFacePrincipal f D ((a,(q,(dₛ,dₜ))),x) -
           scaledTrineFacePrincipal f D ((a,(q,(dₛ,dₜ))),y)‖ ≤ L*‖x-y‖ ∧
        ‖fiberHadamardFactor (scaledTrineFaceZeroth f D) ((a,(q,(dₛ,dₜ))),x) -
           fiberHadamardFactor (scaledTrineFaceZeroth f D) ((a,(q,(dₛ,dₜ))),y)‖ ≤ L*‖x-y‖ := by
  let : ProperSpace Z := FiniteDimensional.proper ℝ Z
  let I : Set Z := closedBall 0 A
  let K' : Set Bkg := Icc (0:ℝ) 1 ×ˢ (K ×ˢ (I ×ˢ I))
  let U' : Set Bkg := univ ×ˢ (U ×ˢ univ)
  have hI : IsCompact I := isCompact_closedBall _ _
  have hK' : IsCompact K' := isCompact_Icc.prod (hK.prod (hI.prod hI))
  have hU' : IsOpen U' := isOpen_univ.prod (hU.prod isOpen_univ)
  have hKU' : K' ⊆ U' := fun p hp ↦ ⟨mem_univ _, hKU hp.2.1, mem_univ _⟩
  have hSub : U' ×ˢ ball (0 : Fibre) r ⊆ scaledTrineFaceFeatureDomain f₀ := by
    intro p hp
    change (p.1.2.1,p.2) ∈ trineSpatialResidualDomain f₀
    exact hDom ⟨hp.1.2.1,hp.2⟩
  obtain ⟨L,hL,hLip⟩ := exists_spatialSplice_fibre_lipschitz_of_compact
    (scaledTrineFacePrincipal f₀ D) (scaledTrineFaceZeroth f₀ D) hK' hU' hKU' hr
    ((contDiffOn_scaledTrineFacePrincipal f₀ D).mono hSub)
    ((contDiffOn_scaledTrineFaceZeroth f₀ D).mono hSub)
  refine ⟨L,hL,?_⟩
  intro f hf a q dₛ dₜ ha hq hds hdt x y hx hy
  obtain ⟨hP,hZ⟩ := scaledTrineFaceCoefficients_eq_of_midpoint D f f₀ hf
  rw [hP,hZ]
  exact hLip (a,(q,(dₛ,dₜ))) ⟨ha,hq,mem_closedBall_zero_iff.2 hds,
    mem_closedBall_zero_iff.2 hdt⟩ x y hx hy

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_scaledTrineFace_fibre_lipschitz_of_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_scaledTrineFace_fibre_lipschitz_of_midpoint
