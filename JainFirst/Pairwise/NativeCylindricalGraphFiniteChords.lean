module

public import JainFirst.Pairwise.NativeCylindricalGraphIncoming

/-!
# Complete cylindrical chord carriers at one retained height

The entire incoming carrier is the disjoint union of the two original
full-dart end chord carriers. Coverage uses the actual lower graph and the
two actual trace incidences, so it retains the full complex crossing and
the whole chord path. The outgoing carrier is already identified exactly.
Finiteness transports from both original end carriers through the same
literal coordinate maps. The height parameter, reference family, and lower
graph support remain unchanged. The separate common-height application
constructs the finite end carriers instead of assuming their finiteness.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.V4 GraphTrace NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (he : edge ∉ s) (a : Dart E → Vec3)
  (L₀ : Set (Dart E → UnitSphere))

local notation "A" => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "P" => originalFinalData hRef upper hUpper a
local notation "C₀" => compactSupport edge L₀
local notation "Rest" => remainingStage edge s
local notation "Incoming" => HamiltonianChord A
  (cobordismFixedBoundaryLower W.incomingProfile C₀) (cobordismFixedBoundaryUpper hR Rest)
local notation "Outgoing" => HamiltonianChord A
  (cobordismFixedBoundaryLower W.outgoingProfile C₀) (cobordismFixedBoundaryUpper hR Rest)

omit edge hRef upper hUpper s he a L₀ in
/-- The two incoming real crossing parameters are distinct by the
proved order of the actual chosen test curve. -/
theorem incomingParameter_injective :
    Function.Injective (NativeCylindricalActualEnds.incomingParameter W) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · have hh : W.torusCrossing = W.antidiagonalCrossing := h
    exact (ne_of_lt W.incoming_crossing_order hh.symm).elim
  · have hh : W.antidiagonalCrossing = W.torusCrossing := h
    exact (ne_of_lt W.incoming_crossing_order hh).elim
  · rfl

/-- Every complete original incoming chord has one of the two exact
complex crossings, not merely the same real coordinate. -/
theorem incomingGraphChord_crossing (c : Incoming) :
    ∃ i : Fin 2, (c.val chordStart).1.1 =
      cobordismFixedPlanarParam W.incomingProfile
        (NativeCylindricalActualEnds.incomingParameter W i) := by
  have hgraph (x : ℝ) (hx : (c.val chordStart).1.1.re = x) :
      (c.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile x := by
    obtain ⟨r, hr⟩ := c.property.1.1
    have hrr : r = (c.val chordStart).1.1.re := by simpa using congrArg Complex.re hr
    have hrx : r = x := hrr.trans hx
    exact hr.symm.trans (congrArg (cobordismFixedPlanarParam W.incomingProfile) hrx)
  obtain h | h := NativeCylindricalDiagonal.incoming_chord_crossing W C₀ Rest A
    (actualSharedData_hamiltonian edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im)) c
  · exact ⟨0, hgraph W.torusCrossing h⟩
  · exact ⟨1, hgraph W.antidiagonalCrossing h⟩

/-- Forgetting the label of the two actual complete incoming fibres is
a bijection onto the entire original incoming Hamiltonian-chord carrier. -/
def incomingGraphChordFibreUnionEquiv :
    (Σ i : Fin 2, {z : Incoming // (z.val chordStart).1.1 =
      cobordismFixedPlanarParam W.incomingProfile
        (NativeCylindricalActualEnds.incomingParameter W i)}) ≃ Incoming :=
  Equiv.ofBijective (fun z ↦ z.2.val) (by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ h
      have hp := congrArg (fun z : Incoming ↦ (z.val chordStart).1.1.re) h
      rw [x.property, y.property] at hp
      have hij : i = j := incomingParameter_injective W (by simpa using hp)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext h)
    · intro z
      obtain ⟨i, hi⟩ := incomingGraphChord_crossing edge hRef upper hUpper W s a L₀ z
      exact ⟨⟨i, z, hi⟩, rfl⟩)

/-- Every incoming generator is precisely an original full-dart torus
or antidiagonal generator, with the same datum, height, and lower support. -/
def incomingGraphChordsEquiv :
    (Σ i : Fin 2, HamiltonianChord (P (endIndex edge s i.succ)) L₀
      (originalUpper (R := R) edge s i.succ)) ≃ Incoming :=
  (Equiv.sigmaCongrRight (fun i ↦
    incomingGraphChordEquiv edge hRef upper hUpper W s he a L₀ i)).trans
      (incomingGraphChordFibreUnionEquiv edge hRef upper hUpper W s a L₀)

/-- Original compact outgoing finiteness gives the complete outgoing
cylindrical chord carrier, not a prescribed finite subset. -/
theorem outgoingGraphChord_finite
    (hFinite : Finite (HamiltonianChord (P (endIndex edge s 0)) L₀
      (originalUpper (R := R) edge s 0))) : Finite Outgoing := by
  have := hFinite
  exact Finite.of_equiv _ (outgoingGraphChordEquiv edge hRef upper hUpper W s a L₀)

include he in
/-- The two original finite incoming end carriers exhaust the complete
incoming cylindrical chord carrier. -/
theorem incomingGraphChord_finite
    (hFinite : ∀ i : Fin 2, Finite (HamiltonianChord (P (endIndex edge s i.succ)) L₀
      (originalUpper (R := R) edge s i.succ))) : Finite Incoming := by
  have := hFinite
  exact Finite.of_equiv _ (incomingGraphChordsEquiv edge hRef upper hUpper W s he a L₀)

include he in
/-- Finiteness of the complete incoming cylindrical carrier is
equivalent to finiteness of both complete original incoming end carriers. -/
theorem incomingGraphChord_finite_iff :
    Finite Incoming ↔ ∀ i : Fin 2,
      Finite (HamiltonianChord (P (endIndex edge s i.succ)) L₀
        (originalUpper (R := R) edge s i.succ)) := by
  constructor
  · intro hFinite i
    have := hFinite
    exact Finite.of_equiv _
      (incomingGraphChordEquiv edge hRef upper hUpper W s he a L₀ i).symm
  · exact incomingGraphChord_finite edge hRef upper hUpper W s he a L₀

include he in
/-- The complete incoming generator count is the sum of the two
original compact end generator counts, under the same retained height. -/
theorem incomingGraphChord_card
    (hFinite : ∀ i : Fin 2, Finite (HamiltonianChord (P (endIndex edge s i.succ)) L₀
      (originalUpper (R := R) edge s i.succ))) :
    Nat.card Incoming = ∑ i : Fin 2,
      Nat.card (HamiltonianChord (P (endIndex edge s i.succ)) L₀
        (originalUpper (R := R) edge s i.succ)) := by
  have := hFinite
  rw [← Nat.card_congr (incomingGraphChordsEquiv edge hRef upper hUpper W s he a L₀)]
  exact Nat.card_sigma

end JainFirst.Pairwise.NativeCylindricalGraph
