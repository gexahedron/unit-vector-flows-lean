module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PaperGeometry
public import JainFirst.Floer.MinimalDiscSimplicityLocal
public import JainFirst.Floer.MinimalDiscSimplicity

/-!
# A retained regular point of the original marked disc

The original representative of every trine or equator face has area `2π`.
Consequently it is nonconstant, and unique continuation supplies an interior
point at which its differential is injective.  The choice below depends only
on the original face.  In particular it precedes the attaching node, the
insertion scale and every local scale chart, and does not replace the marked
representative by another representative of its quotient class.

This file supplies a geometric reference for disc observations.  It does not
assert that every interior point is regular or that a rescaled reference
point remains in the insertion core at every positive scale.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer Floer.V4 Floer.SplitProduct NativeDiscFacePreglue
  Pairwise.TrineAmbient Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {side : Bool}

/-- Positive area rules out constancy for the actual original representative,
on both sides of the complete original face carrier. -/
theorem trineFibreDisc_nonconstant (b : TrineFaceFibre F a x side) :
    (fibreDisc b).disc.Nonconstant := by
  by_contra hconstant
  have hzero := (fibreDisc b).disc.area_eq_zero_of_not_nonconstant
    (form := trineProductForm) hconstant
  rw [DiscCollarPreglueCloseness.trineFibreDisc_area_two_pi F a b] at hzero
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne' hzero

/-- A regular source point exists for the same original marked disc, without
choosing a normalized representative or an additional simplicity premise. -/
theorem exists_trineFibreDisc_immersed_point (b : TrineFaceFibre F a x side) :
    ∃ z ∈ openDisc,
      Injective (mfderiv 𝓘(ℝ, ℂ) triangleModel (fibreDisc b).disc z) := by
  have hhol := fibreDisc_holomorphic b
  obtain ⟨z, hz, hregular⟩ := hhol.exists_regular_mem_open
    (trineFibreDisc_nonconstant b) isOpen_ball (Subset.refl openDisc)
    ⟨0, mem_ball_self zero_lt_one⟩
  exact ⟨z, hz, (hhol.injective_mfderiv_iff hz).2 hregular⟩

/-- A chosen regular point belongs to the literal original representative.
It is not a new marked-disc representative. -/
structure OriginalDiscCentre (b : TrineFaceFibre F a x side) where
  point : ℂ
  mem_open : point ∈ openDisc
  injective : Injective
    (mfderiv 𝓘(ℝ, ℂ) triangleModel (fibreDisc b).disc point)

/-- Fix the regular point once per original face, before the node and scale. -/
def originalDiscCentre (b : TrineFaceFibre F a x side) : OriginalDiscCentre b where
  point := (exists_trineFibreDisc_immersed_point b).choose
  mem_open := (exists_trineFibreDisc_immersed_point b).choose_spec.1
  injective := (exists_trineFibreDisc_immersed_point b).choose_spec.2

theorem originalDiscCentre_mem_open (b : TrineFaceFibre F a x side) :
    (originalDiscCentre b).point ∈ openDisc :=
  (originalDiscCentre b).mem_open

theorem originalDiscCentre_injective (b : TrineFaceFibre F a x side) :
    Injective (mfderiv 𝓘(ℝ, ℂ) triangleModel (fibreDisc b).disc
      (originalDiscCentre b).point) :=
  (originalDiscCentre b).injective

end JainFirst.Unconditional.DiscPhysicalNormalization
