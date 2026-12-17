module

public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
public import JainFirst.Pairwise.NativeCylindricalDiagonalCounts

/-!
# End geometry for the constructed original cylindrical datum

The original full-dart references and the retained height parameter already
construct `actualSharedData`. Here its actual zero Hamiltonian, planar block
and three full end blocks discharge the geometric premises of the original
cylindrical rigidity and triangular-order theorems. No new datum, height,
projection-compatibility certificate or regular perturbation is selected.

The lower compact support and remaining upper support stay explicit. These
are statements about all original strips for those literal boundary sets;
analytic brane attachment and a regular admissible family are separate.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff BigOperators

namespace JainFirst.Pairwise.NativeCylindricalActualEnds

open Floer Floer.SplitProduct GraphTrace NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option maxErrors 1

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Rest" => (RD → UnitSphere)
local notation "Compact" => NativeCylindricalReindex.Compact edge
local notation "Irest" => sphereProductModel RD
local notation "Icompact" => NativeCylindricalReindex.compactModel edge
local notation "Iedge" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) Irest)
local notation "Ambient" => CobordismFixedBoundaryAmbient Rest
local notation "Full" => (Dart E → UnitSphere)
local notation "Ifull" => sphereProductModel (Dart E)
local notation "π" => cobordismFixedBoundary_planarProjection (N := Rest) (I := Irest)

private instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
private instance : IsManifold Irest ∞ Rest :=
  TauCeti.instIsManifoldPi (I := fun _ : RD ↦ 𝓡 2) (M := fun _ : RD ↦ UnitSphere)

variable {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))

/-- The literal original datum has the standard planar block globally;
the exterior projection condition is therefore a conclusion. -/
theorem shared_projection_J (s : Finset E) (a : Dart E → Vec3) (c t : ℝ)
    (p : Ambient) (v : TangentSpace Iedge p) :
    mvfderiv Iedge π p
        ((actualSharedData edge hRef upper hUpper s a c).complexStructure.tangentEndomorphism
          (t, p) v) = Complex.I * mvfderiv Iedge π p v :=
  NativeCylindricalEdgeFirst.data_projection_J RD
    (actualCompactLower_compatible edge hRef upper hUpper a)
    (actualCompactEnds edge hRef upper hUpper s a) c t p v

/-- The actual Hamiltonian vector field has zero planar projection for
the same constructed datum, with no projected-field premise. -/
theorem shared_projection_H (s : Finset E) (a : Dart E → Vec3) (c t : ℝ)
    (p : Ambient) :
    mvfderiv Iedge π p
      ((NativeCylindricalEdgeFirst.edgeForm RD).hamiltonianVectorField
        (fun y ↦ (actualSharedData edge hRef upper hUpper s a c).hamiltonian (t, y)) p) = 0 :=
  NativeCylindricalEdgeFirst.data_projection_H RD
    (actualCompactLower_compatible edge hRef upper hUpper a)
    (actualCompactEnds edge hRef upper hUpper s a) c t p

/-- Every retained original compact end has its actual zero Hamiltonian. -/
theorem compactEnd_hamiltonian (s : Finset E) (a : Dart E → Vec3)
    (i : Fin 3) (t : ℝ) (p : Compact) :
    (actualCompactEnds edge hRef upper hUpper s a i).hamiltonian (t, p) = 0 := rfl

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (a : Dart E → Vec3)

local notation "A" => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)

/-- The exact exterior premise of the native geometric consumers follows
from the constructed datum, on the same test window. -/
theorem shared_exterior_J (t : ℝ) (p : Ambient)
    (_hp : π p ∈ NativeCylindricalDiagonal.exteriorRegion W)
    (v : TangentSpace Iedge p) :
    mvfderiv Iedge π p ((A).complexStructure.tangentEndomorphism (t, p) v) =
      Complex.I * mvfderiv Iedge π p v :=
  shared_projection_J edge hRef upper hUpper s a _ t p v

/-- The full vertical end equation is the identical original compact
equation at each of the three actual selected crossings. -/
theorem shared_vertical_J (i : Fin 3) (t : ℝ) (p : Compact)
    (v : TangentSpace Icompact p) :
    (A).complexStructure.tangentEndomorphism
        (t, ((nativeCylindricalSelectedEndPoint W i, p.1), p.2)) ((0, v.1), v.2) =
      ((0, ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
        (t, p) v).1),
        ((actualCompactEnds edge hRef upper hUpper s a i).complexStructure.tangentEndomorphism
          (t, p) v).2) := by
  have h := NativeCylindricalEdgeFirst.data_at_selected_end RD
    (actualCompactLower_compatible edge hRef upper hUpper a)
    (actualCompactEnds edge hRef upper hUpper s a) W (fun _ _ _ ↦ rfl)
    i t p ((0, v.1), v.2)
  simpa only [actualSharedData, Prod.eta, mul_zero] using h.2

variable (P' : Set (NativeCylindricalReindex.Compact edge))
  (rest : Set (NativeCylindricalReindex.RemainingDart edge → UnitSphere))

local notation "hA" => actualSharedData_hamiltonian edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "hπ" => shared_exterior_J edge hRef upper hUpper W s a

section Incoming

variable {input output : HamiltonianChord
    (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
    (cobordismFixedBoundaryLower W.incomingProfile P')
    (cobordismFixedBoundaryUpper hR rest)}

/-- The original shared datum forces the actual incoming end order.
The native output is the negative longitudinal end. -/
theorem incoming_end_order (u : Strip A input output) :
    (output.val chordStart).1.1.re ≤ (input.val chordStart).1.1.re :=
  NativeCylindricalDiagonal.incoming_end_order W P' rest A hA hπ u

/-- Equality of the actual incoming end coordinates makes the entire
lower boundary constant for the constructed datum. -/
theorem incoming_lower_constant (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map (q, chordStart)).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalDiagonal.incoming_same_end_lower_constant W P' rest A hA hπ u he

/-- Every original equal-end incoming strip for the constructed datum
lies entirely in its actual planar fibre, including all four faces. -/
theorem incoming_constant_projection (u : Strip A input output)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalDiagonal.incoming_same_end_constant_projection W P' rest A hA hπ u he

/-- The forbidden incoming direction has no original strip for the
constructed datum; compatibility with planar projection is already proved. -/
theorem incoming_forbidden_empty
    (hnegative : (output.val chordStart).1.1.re = W.torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = W.antidiagonalCrossing) :
    IsEmpty (Strip A input output) :=
  NativeCylindricalDiagonal.incoming_torus_to_antidiagonal_empty W P' rest A hA hπ
    hnegative hpositive

/-- The complete original isolated quotient in the forbidden direction
is empty for that same constructed baseline. -/
theorem incoming_forbidden_isolated_empty
    (hnegative : (output.val chordStart).1.1.re = W.torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = W.antidiagonalCrossing) :
    IsEmpty (IsolatedStrip input output) :=
  NativeCylindricalDiagonal.incoming_forbidden_isolated_empty W P' rest A hA hπ
    hnegative hpositive

/-- Every finite weighting of the forbidden original isolated fibre
vanishes; no regularity or supplied zero-count equation is used. -/
theorem incoming_forbidden_weighted_count_zero {K : Type} [AddCommMonoid K]
    (hnegative : (output.val chordStart).1.1.re = W.torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = W.antidiagonalCrossing)
    [Fintype (IsolatedStrip input output)] (weight : IsolatedStrip input output → K) :
    ∑ q : IsolatedStrip input output, weight q = 0 :=
  NativeCylindricalDiagonal.incoming_forbidden_weighted_count_zero W P' rest A hA hπ
    hnegative hpositive weight

end Incoming

section Outgoing

variable {input output : HamiltonianChord
    (actualSharedData edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
    (cobordismFixedBoundaryLower W.outgoingProfile P')
    (cobordismFixedBoundaryUpper hR rest)}

/-- Every original outgoing strip for the constructed datum has constant
projection, without supplying any equality of its end coordinates. -/
theorem outgoing_constant_projection (u : Strip A input output) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 :=
  NativeCylindricalDiagonal.outgoing_constant_projection W P' rest A hA hπ u

/-- The complete original outgoing map lies in the actual selected
crossing fibre of the same trace radius. -/
theorem outgoing_projection_eq_crossing (u : Strip A input output) :
    ∀ q, (u.map q).1.1 =
      (⟨W.outgoingCrossing, -4 * R * horizontalTraceRotation.im⟩ : ℂ) :=
  NativeCylindricalDiagonal.outgoing_projection_eq_crossing W P' rest A hA hπ u

end Outgoing

end JainFirst.Pairwise.NativeCylindricalActualEnds
