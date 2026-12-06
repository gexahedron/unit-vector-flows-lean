module

public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCoordinates
public import JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight

/-!
# Protection of every original cylindrical chord from the common end support

The statement is uniform over every zero-Hamiltonian cylindrical datum with
the original graph labels. Projection at an actual test-curve crossing gives
a compact seed end chord. The original trace support identities and the same
retained collar place its entire path outside the exact compact variation
closure. No complex-structure equation, regularity or finite carrier premise
is needed.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.CylindricalEndData JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)

local notation "Full" => (Dart E → UnitSphere)
local notation "Ifull" => sphereProductModel (Dart E)
local notation "RD" => RemainingDart edge
local notation "Ambient" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "σ" => sphereProductForm (Dart E)

variable
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  (Q : EndFamily hRef upper hUpper a U)
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (s : Finset E)
  (hU : EndCollar G edge hRef upper hUpper hR a U)
  (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
  (hA : ∀ t x, A.hamiltonian (t, x) = 0)

local notation "L" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Rest" => remainingStage edge s

include hU hA

/-- Projecting at any genuine end fibre produces an original compact end
chord with the same whole path, which is protected by the retained collar. -/
theorem cylindricalChord_not_mem_compactEndSupport
    (profile : ℝ → ℝ) (x : ℝ) (k : Fin 3)
    (hFibre : NativeCylindricalDiagonal.Fibre.compactUpper hR Rest
        (cobordismFixedPlanarParam profile x) =
      compactSupport edge (originalUpper (R := R) edge s k))
    (g : HamiltonianChord A (cobordismFixedBoundaryLower profile L)
      (cobordismFixedBoundaryUpper hR Rest))
    (hc : (g.val chordStart).1.1 = cobordismFixedPlanarParam profile x)
    (t : ℝ) (τ : ChordInterval) :
    (t, NativeCylindricalDiagonal.Fibre.compactProjection (g.val τ)) ∉
      compactEndSupport Q edge s := by
  let B := actualCompactEnds edge hRef upper hUpper s a k
  have hB : ∀ r y, B.hamiltonian (r, y) = 0 := fun _ _ ↦ rfl
  let z₀ := NativeCylindricalDiagonal.Fibre.projectChord hR profile x L Rest A B hA hB g hc
  let z := upperChordEquiv edge B L _ _ hFibre z₀
  have hprotected := compactSeedChord_not_mem_support Q edge s G hR hU (endIndex edge s k)
  rw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (endIndex edge s k),
    ← originalUpper_eq_endRange edge (Fact.out (p := R < 1 / 8)) s k] at hprotected
  have hz := hprotected z t τ
  have hval : z.val τ = NativeCylindricalDiagonal.Fibre.compactProjection (g.val τ) := by
    simp only [z, upperChordEquiv_val, z₀, NativeCylindricalDiagonal.Fibre.projectChord_val]
  rwa [hval] at hz

/-- Every chord over the unique outgoing crossing is protected, at all
transverse times and for every point of the complete original chord path. -/
theorem outgoingChord_not_mem_compactEndSupport
    (g : HamiltonianChord A (cobordismFixedBoundaryLower W.outgoingProfile L)
      (cobordismFixedBoundaryUpper hR Rest))
    (t : ℝ) (τ : ChordInterval) :
    (t, NativeCylindricalDiagonal.Fibre.compactProjection (g.val τ)) ∉
      compactEndSupport Q edge s :=
  cylindricalChord_not_mem_compactEndSupport G edge Q s hU A hA
    W.outgoingProfile W.outgoingCrossing 0 (outgoing_compactUpper edge W s) g
    (NativeCylindricalDiagonal.Fibre.outgoing_chord_point W L Rest A hA g) t τ

omit hU hA in
/-- Lower-label membership upgrades equality of real crossing coordinates
to equality of the literal complex test-curve crossing. -/
theorem incomingChord_point_of_re
    (g : HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile L)
      (cobordismFixedBoundaryUpper hR Rest)) (x : ℝ)
    (hx : (g.val chordStart).1.1.re = x) :
    (g.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile x := by
  obtain ⟨r, hr⟩ := g.property.1.1
  have hrr : r = (g.val chordStart).1.1.re := by simpa using congrArg Complex.re hr
  exact hr.symm.trans (congrArg (cobordismFixedPlanarParam W.incomingProfile) (hrr.trans hx))

/-- Both complete incoming chord fibres are protected at every proper
stage. The proof uses the actual torus and antidiagonal incidences. -/
theorem incomingChord_not_mem_compactEndSupport (he : edge ∉ s)
    (g : HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile L)
      (cobordismFixedBoundaryUpper hR Rest))
    (t : ℝ) (τ : ChordInterval) :
    (t, NativeCylindricalDiagonal.Fibre.compactProjection (g.val τ)) ∉
      compactEndSupport Q edge s := by
  obtain hx | hx := NativeCylindricalDiagonal.incoming_chord_crossing W L Rest A hA g
  · apply cylindricalChord_not_mem_compactEndSupport G edge Q s hU A hA
      W.incomingProfile W.torusCrossing 1 _ g
      (incomingChord_point_of_re G edge W s A g _ hx) t τ
    exact selected_compactUpper edge W s he 1
  · apply cylindricalChord_not_mem_compactEndSupport G edge Q s hU A hA
      W.incomingProfile W.antidiagonalCrossing 2 _ g
      (incomingChord_point_of_re G edge W s A g _ hx) t τ
    exact selected_compactUpper edge W s he 2

end JainFirst.Unconditional.CylindricalAlignedMembers
