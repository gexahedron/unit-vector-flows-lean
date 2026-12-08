module

public import JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation
public import JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Pairwise.MixedStageCobordismRelativeSphereRotation

/-!
# The actual rotation of a constant physical sphere end

At an actual constant end, every vertical subdivision point is the same
sphere point, so the finite product of those rotations is the identity.
The result applies to the chosen transport's full endpoint frame.
-/

@[expose] public noncomputable section

open Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d => ite (d = true) chordFinish chordStart

/-- The originally certified spherical factor has literally the same
tangent frame across its constant physical chord at either end. -/
theorem certifiedSphereFrame_const_on_physicalEnd
    (u : C(Square,UnitSphere)) (T : SphereStripTransport u)
    (positive : Bool) {a : UnitSphere} (ha : ∀ t, u (face positive,t) = a)
    (t t' : ChordInterval) (x : R²) :
    (show R² from (mixedStageCobordismRelativeCertifiedSphereFrame u T).frame (face positive,t) x) =
      (show R² from (mixedStageCobordismRelativeCertifiedSphereFrame u T).frame (face positive,t') x) := by
  obtain ⟨n,p,A,r,hr,hF⟩ := T.tailFormula positive
  have hInside (τ : ChordInterval) :
      if positive then r ≤ ((face positive,τ).1 : ℝ) else ((face positive,τ).1 : ℝ) ≤ r := by
    cases positive
    · change 0 ≤ r
      exact hr.le
    · change r ≤ 1
      exact hr.le
  have hRead (τ : ChordInterval) : T.matrix (face positive,τ) =
      spherePairRotationMatrix (ofLp (p : Vec3)) (ofLp (a : Vec3)) * A := by
    have h := hF (face positive,τ) (hInside τ)
    simp_rw [ha] at h
    rw [sphereTransportMatrix_eq_one_of_eq_const _ _ (unitSphere_dotProduct_self a)
      (fun _ _ ↦ rfl),one_mul] at h
    exact h
  have hRot : mixedStageCobordismRelativeCertifiedRotation u T (face positive,t) =
      mixedStageCobordismRelativeCertifiedRotation u T (face positive,t') := by
    apply Subtype.ext
    exact (hRead t).trans (hRead t').symm
  rw [mixedStageCobordismRelativeCertifiedSphereFrame_apply,
    mixedStageCobordismRelativeCertifiedSphereFrame_apply,hRot]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.certifiedSphereFrame_const_on_physicalEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.certifiedSphereFrame_const_on_physicalEnd
