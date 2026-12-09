module

public import JainFirst.Pairwise.TrineGlobalStrips

/-! The two semicircles define different unparametrized strips on each clean
component. The distinction is the sign of the first sphere's second coordinate. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14 Simplification15.BalancedNative

/-- The first longitude coordinate separates the two open semicircles. -/
theorem circleMap_axisPoint_secondCoordinate (other : Bool) (q : ℝ) :
    (((circleMap other (axisPoint q)).1 : Vec3) 1)=Real.sin q := by
  cases other <;>
    simp [circleMap,otherAmbientMap,swapLast,ambientMap,
      SphereCylinder.nativeAnglePoint_coe,SphereCylinder.angleVector,
      firstAngle,coordinates_apply,axisPoint,SphereCylinder.radius]

theorem globalArcMap_secondCoordinate (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (s : ℝ) (t : ChordInterval) :
    (((globalArcMap other negative ε hε (stripParameter s,t)).1 : Vec3) 1)=
      Real.sin (arcAngle negative ε s) := by
  change (((circleMap other (axisPoint (flatArc negative ε hε (stripParameter s,t)).1)).1 : Vec3) 1)=_
  rw [flatArc_finite]
  exact circleMap_axisPoint_secondCoordinate other _

/-- The positive and negative open semicircles cannot meet, even after an arbitrary shift. -/
theorem globalArcMap_halves_disjoint (other : Bool) (ε : ℝ) (hε : 0<ε)
    (s r : ℝ) (t u : ChordInterval) :
    globalArcMap other false ε hε (stripParameter s,t) ≠
      globalArcMap other true ε hε (stripParameter r,u) := by
  intro h
  have hy := congrArg (fun p : TrineProduct ↦ (p.1 : Vec3) 1) h
  rw [globalArcMap_secondCoordinate,globalArcMap_secondCoordinate] at hy
  have hs : 0<Real.sin (arcAngle false ε s) := by
    change 0<Real.sin (positiveGradientAngle ε s)
    rw [sin_positiveGradientAngle]
    exact div_pos zero_lt_one (Real.cosh_pos _)
  have hr : Real.sin (arcAngle true ε r)<0 := by
    change Real.sin (-positiveGradientAngle ε r)<0
    rw [Real.sin_neg,sin_positiveGradientAngle]
    exact neg_neg_of_pos (div_pos zero_lt_one (Real.cosh_pos _))
  linarith

/-- The actual translation class of one displayed global strip. -/
def globalArcClass (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    StripModuli (globalArcChord other ε true) (globalArcChord other ε false) :=
  Quotient.mk _ ⟨globalArcStrip other negative ε hε,
    globalArcStrip_nonstationary other negative ε hε⟩

/-- Each clean component contributes two distinct explicit translation classes. -/
theorem globalArcClass_injective (other : Bool) (ε : ℝ) (hε : 0<ε) :
    Function.Injective (fun negative ↦ globalArcClass other negative ε hε) := by
  intro n m h
  cases n <;> cases m
  · rfl
  · obtain ⟨a,ha⟩ := Quotient.exact h
    exact False.elim (globalArcMap_halves_disjoint other ε hε 0 (0+a)
      chordStart chordStart (ha 0 chordStart))
  · obtain ⟨a,ha⟩ := Quotient.exact h.symm
    exact False.elim (globalArcMap_halves_disjoint other ε hε 0 (0+a)
      chordStart chordStart (ha 0 chordStart))
  · rfl

end JainFirst.Pairwise.TrineAmbient
