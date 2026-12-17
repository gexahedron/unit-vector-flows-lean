module

public import JainFirst.Pairwise.EdgeCircleLift

@[expose] public section

/-!
# The actual lift of an embedded reduced trace

The edge zero level is an explicit product with the circle, so its trace lift is
a product map followed by an actual ambient embedding. No principal-bundle
lifting theorem or abstract symplectic-reduction map is needed.
-/

namespace JainFirst.Pairwise.EdgeCircleLift

noncomputable section
open Topology

/-- The product trivialization including an arbitrary unchanged factor. -/
def traceLiftHomeomorph (C : Type*) [TopologicalSpace C] :
    ((C × Base) × Circle) ≃ₜ C × ZeroLevel :=
  (Homeomorph.prodAssoc C Base Circle).trans
    ((Homeomorph.refl C).prodCongr bundleHomeomorph)

/-- The actual lifted trace in the actual product of two spheres. -/
def traceLift {C W : Type*} (F : W → C × Base) (x : W × Circle) :
    C × (UnitSphere × UnitSphere) :=
  ((F x.1).1, (lift (F x.1).2 x.2 : UnitSphere × UnitSphere))

/-- An embedded reduced trace has an embedded circle lift. -/
theorem isEmbedding_traceLift {C W : Type*} [TopologicalSpace C] [TopologicalSpace W]
    {F : W → C × Base} (hF : IsEmbedding F) : IsEmbedding (traceLift F) := by
  have h₁ := hF.prodMap (IsEmbedding.id (X := Circle))
  have h₂ := (traceLiftHomeomorph C).isEmbedding.comp h₁
  have h₃ := (IsEmbedding.id (X := C)).prodMap
    (IsEmbedding.subtypeVal (p := fun p : UnitSphere × UnitSphere ↦ p ∈ zeroLevelSet))
  exact h₃.comp h₂

/-- The lifted trace's sphere pair is antidiagonal exactly on the corresponding
reduced arc. -/
theorem traceLift_antidiagonal_iff {C W : Type*} (F : W → C × Base) (x : W × Circle) :
    ((traceLift F x).2.1 : Vec3) = -((traceLift F x).2.2 : Vec3) ↔
      (F x.1).2.2 = -1 :=
  lift_antidiagonal_iff (F x.1).2 x.2

/-- The lifted trace's sphere pair lies on the equatorial torus exactly when its
reduced height is zero. -/
theorem traceLift_equators_iff {C W : Type*} (F : W → C × Base) (x : W × Circle) :
    ((traceLift F x).2.1 : Vec3) 2 = 0 ∧ ((traceLift F x).2.2 : Vec3) 2 = 0 ↔
      ((F x.1).2.1 : ℝ) = 0 :=
  lift_equators_iff (F x.1).2 x.2

end
end JainFirst.Pairwise.EdgeCircleLift
