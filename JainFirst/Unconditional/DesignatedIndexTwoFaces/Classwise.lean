module

public import JainFirst.Unconditional.DesignatedIndexTwoFaces.Core

/-! The exact full relative-class restriction of the designated faces
is also finite, without changing its carrier or the stable end class. -/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedIndexTwoFaces

open Floer Floer.V2 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {D : NativeInterface.Geometry (form := form) L}
  {a b : O} {J : O → SmoothAlmostComplexStructure I M} {μ : ∀ j, DiscClass (L j) → ℤ}
  {input output : D.Generators a b}

/-- Actual fixed-full-class boundary subset in the original stable
compactification, not a finite encoding of possible relative classes. -/
theorem finite_native_designated_faces_of_class
    (hFaces : Finite (StableEnds D J μ ![a,b] (unaryInputs D a b input) output))
    (B : PolygonClass (TopCat.of M) L) :
    Finite {e : StableEnds D J μ ![a,b] (unaryInputs D a b input) output //
      stableEndClass D J μ ![a,b] (unaryInputs D a b input) output e = B} := by
  let := hFaces
  exact Finite.of_injective Subtype.val Subtype.val_injective

end JainFirst.Unconditional.DesignatedIndexTwoFaces

/-- info: 'JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_native_designated_faces_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedIndexTwoFaces.finite_native_designated_faces_of_class
