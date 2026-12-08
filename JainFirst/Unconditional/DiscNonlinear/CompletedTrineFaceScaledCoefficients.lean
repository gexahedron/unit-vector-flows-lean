module

public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import Mathlib.Tactic.Module

/-! Exact scaled physical coefficients before completing at a chosen
source norm. The Hamiltonian term is scaled too, while the source
derivative slots carry the true scaled first jets. Smoothness includes
a=0 in the compact feature closure. -/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Z" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "Fibre" => TrineArcFibre
local notation "SJet" => ((ℝ × Jets) × Fibre)

variable (f : C(Square,TrineProduct)) (D : StripData trineProductForm)

def scaledTrineFaceJetForget (u : SJet) : Jets × Fibre := (u.1.2,u.2)

def scaledTrineFaceJetZero (u : SJet) : Jets × Fibre := ((u.1.2.1,(0,0)),u.2)

theorem scaledTrineFaceJetPrimary_eq (u : SJet) :
    trineSpatialResidualPrimary (scaledTrineFaceJetZero u) =
      trineSpatialResidualPrimary (scaledTrineFaceJetForget u) := rfl

def scaledTrineFaceFeatureDomain : Set SJet :=
  (trineSpatialResidualPrimary ∘ scaledTrineFaceJetForget) ⁻¹' trineSpatialResidualDomain f

def scaledTrineFacePrincipal (u : SJet) : Fibre →L[ℝ] Fibre :=
  trineSpatialResidualPrincipal f D (scaledTrineFaceJetForget u)

/-- The second term corrects the old unscaled Hamiltonian contribution.
Both jet slots of the first term already use the actual source frame. -/
def scaledTrineFaceZeroth (u : SJet) : Fibre :=
  trineSpatialResidualZeroth f D (scaledTrineFaceJetForget u) +
    (u.1.1 - 1) • trineSpatialResidualZeroth f D (scaledTrineFaceJetZero u)

theorem contDiffOn_scaledTrineFacePrincipal :
    ContDiffOn ℝ ∞ (scaledTrineFacePrincipal f D) (scaledTrineFaceFeatureDomain f) := by
  have h : ContDiff ℝ ∞ scaledTrineFaceJetForget := by
    unfold scaledTrineFaceJetForget
    fun_prop
  exact (contDiffOn_trineSpatialResidualPrincipal f D).comp h.contDiffOn (fun _ hu ↦ hu)

theorem contDiffOn_scaledTrineFaceZeroth :
    ContDiffOn ℝ ∞ (scaledTrineFaceZeroth f D) (scaledTrineFaceFeatureDomain f) := by
  have h₁ : ContDiff ℝ ∞ scaledTrineFaceJetForget := by
    unfold scaledTrineFaceJetForget
    fun_prop
  have h₂ : ContDiff ℝ ∞ scaledTrineFaceJetZero := by
    unfold scaledTrineFaceJetZero
    fun_prop
  have hA := (contDiffOn_trineSpatialResidualZeroth f D).comp h₁.contDiffOn
    (fun _ hu ↦ hu : MapsTo scaledTrineFaceJetForget (scaledTrineFaceFeatureDomain f)
      (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f))
  have hB := (contDiffOn_trineSpatialResidualZeroth f D).comp h₂.contDiffOn
    (show MapsTo scaledTrineFaceJetZero (scaledTrineFaceFeatureDomain f)
        (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f) from fun u hu ↦ by
      change trineSpatialResidualPrimary (scaledTrineFaceJetZero u) ∈ trineSpatialResidualDomain f
      rwa [scaledTrineFaceJetPrimary_eq])
  exact hA.add (((contDiff_fst.comp contDiff_fst).sub contDiff_const).contDiffOn.smul hB)

theorem scaledTrineFacePrincipal_exact (a : ℝ) (b dₛ dₜ : Z) (v : Fibre) :
    scaledTrineFacePrincipal f D ((a,(b,(a • dₛ,a • dₜ))),v) =
      trineSpatialResidualPrincipal f D ((b,(dₛ,dₜ)),v) := rfl

theorem scaledTrineFaceZeroth_exact (a : ℝ) (b dₛ dₜ : Z) (v : Fibre) :
    scaledTrineFaceZeroth f D ((a,(b,(a • dₛ,a • dₜ))),v) =
      a • trineSpatialResidualZeroth f D ((b,(dₛ,dₜ)),v) := by
  unfold scaledTrineFaceZeroth scaledTrineFaceJetForget scaledTrineFaceJetZero
    trineSpatialResidualZeroth trineSpatialResidualPrimary
  dsimp only
  simp only [map_zero, zero_sub, map_neg, map_smul, map_add, map_sub]
  module

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_scaledTrineFacePrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_scaledTrineFacePrincipal

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_scaledTrineFaceZeroth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_scaledTrineFaceZeroth

/-- info: 'JainFirst.Pairwise.TrineAmbient.scaledTrineFaceZeroth_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.scaledTrineFaceZeroth_exact
