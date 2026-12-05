module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleReadback
public import JainFirst.Pairwise.NativeCylindricalDiagonalCounts

/-!
# End geometry for every member of the actual admissible family

The original end-order and planar-rigidity arguments apply to every supported
compatible perturbation constructed around the same full-dart cylindrical
datum.  The zero Hamiltonian and exterior complex-structure equations are
proved properties of that family.  There is no supplied split certificate,
image-containment hypothesis or regularity assumption.

All statements retain the original complete native strip carrier and its
translation quotient.  Regular parameter selection and the off-diagonal
compactification remain separate analytic obligations.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff BigOperators

namespace JainFirst.Pairwise.NativeCylindricalAdmissibleEnds

open Floer Floer.SplitProduct GraphTrace NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

private instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
private instance {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
  {s : Finset E} {a : Dart E → Vec3}
  (F : ActualFamily W edge hRef upper hUpper s a)
  (b : JainFirst.Analysis.HilbertParameters)
  (P' : Set (NativeCylindricalReindex.Compact edge))
  (rest : Set (NativeCylindricalReindex.RemainingDart edge → UnitSphere))

local notation "A" => F.data b
local notation "hA" => ActualFamily.hamiltonian_zero F b
local notation "hπ" => ActualFamily.exterior_J F b

section Incoming

variable {input output : HamiltonianChord (F.data b)
    (cobordismFixedBoundaryLower W.incomingProfile P')
    (cobordismFixedBoundaryUpper hR rest)}

/-- The native output is the negative longitudinal end.  Its actual planar
coordinate is at most that of the native input for every family member. -/
theorem incoming_end_order (u : Strip A input output) :
    (output.val chordStart).1.1.re ≤ (input.val chordStart).1.1.re :=
  NativeCylindricalDiagonal.incoming_end_order W P' rest A hA hπ u

/-- Equality of the actual incoming end coordinates forces the entire
lower boundary to be constant for every permitted parameter. -/
theorem incoming_lower_constant (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map (q, chordStart)).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalDiagonal.incoming_same_end_lower_constant W P' rest A hA hπ u he

/-- Every equal-end strip of the same perturbed datum stays in its actual
planar fibre on the whole compactified source, including all four faces. -/
theorem incoming_constant_projection (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalDiagonal.incoming_same_end_constant_projection W P' rest A hA hπ u he

/-- The original forbidden incoming strip carrier is empty throughout the
family, before imposing any index or finite-count hypothesis. -/
theorem incoming_forbidden_empty
    (hnegative : (output.val chordStart).1.1.re = W.torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = W.antidiagonalCrossing) :
    IsEmpty (Strip A input output) :=
  NativeCylindricalDiagonal.incoming_torus_to_antidiagonal_empty W P' rest A hA hπ
    hnegative hpositive

theorem incoming_forbidden_isolated_empty
    (hnegative : (output.val chordStart).1.1.re = W.torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = W.antidiagonalCrossing) :
    IsEmpty (IsolatedStrip input output) :=
  NativeCylindricalDiagonal.incoming_forbidden_isolated_empty W P' rest A hA hπ
    hnegative hpositive

/-- Every original weighting of that forbidden finite isolated fibre has
zero count.  Neither regularity nor a matrix identity is supplied. -/
theorem incoming_forbidden_weighted_count_zero {K : Type} [AddCommMonoid K]
    (hnegative : (output.val chordStart).1.1.re = W.torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = W.antidiagonalCrossing)
    [Fintype (IsolatedStrip input output)] (weight : IsolatedStrip input output → K) :
    ∑ q : IsolatedStrip input output, weight q = 0 :=
  NativeCylindricalDiagonal.incoming_forbidden_weighted_count_zero W P' rest A hA hπ
    hnegative hpositive weight

end Incoming

section Outgoing

variable {input output : HamiltonianChord (F.data b)
    (cobordismFixedBoundaryLower W.outgoingProfile P')
    (cobordismFixedBoundaryUpper hR rest)}

/-- Every outgoing strip of every family member has constant projection;
no equality of end coordinates is an additional input. -/
theorem outgoing_constant_projection (u : Strip A input output) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalDiagonal.outgoing_constant_projection W P' rest A hA hπ u

/-- The constant is the unique original outgoing crossing of the retained
trace and test curve, with the original height normalization. -/
theorem outgoing_projection_eq_crossing (u : Strip A input output) :
    ∀ q, (u.map q).1.1 =
      (⟨W.outgoingCrossing, -4 * R * horizontalTraceRotation.im⟩ : ℂ) :=
  NativeCylindricalDiagonal.outgoing_projection_eq_crossing W P' rest A hA hπ u

end Outgoing

end JainFirst.Pairwise.NativeCylindricalAdmissibleEnds
