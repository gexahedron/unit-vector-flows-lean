module

public import JainFirst.Unconditional.CylindricalRegularity.Interfaces
public import JainFirst.Pairwise.NativeCylindricalAdmissibleEndGeometry

/-!
# X4: chord classification for the cross class

Agent `crx` (5 Dec 2026), package X4 of `research/agents/cyl_regularity/survey/PLAN.md`.

* `incoming_chord_start`: for any zero-Hamiltonian datum on the cylindrical target, every chord from the incoming
  test graph to the trace starts over one of the two literal incoming crossings, at the height `0` (torus fibre)
  or `8R·Im(rot)` (antidiagonal fibre) (`NativeCylindricalTestWindow.incoming_incidence_with_remaining`).
* `incoming_cross_heights`: two such chords over different planar points start at the heights `0` and
  `8R·Im(rot)`, in either order. This is the premise `hEnds` of X1 and of the strata of X3.
* `outgoing_samePlanarEnd`: every outgoing strip of every member of a retained family has equal planar ends
  (`NativeCylindricalAdmissibleEnds.outgoing_constant_projection`), so the outgoing profile has no cross strip.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Cross

open JainFirst.Analysis JainFirst.Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Incoming

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {A : StripData (form D)} (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
  {P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))} {rest : Set (D → UnitSphere)}

include hZero in
/-- Every incoming chord starts over the torus crossing at height `0` or over the antidiagonal crossing at
height `8R·Im(rot)`. -/
theorem incoming_chord_start
    (g : HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) :
    ((g.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile W.torusCrossing ∧
        (g.val chordStart).1.1.im = 0) ∨
      ((g.val chordStart).1.1 = cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing ∧
        (g.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) := by
  obtain ⟨h₀, h₁, -, -⟩ := g.property
  have hfin : g.val chordFinish = g.val chordStart :=
    JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g chordFinish
  rw [hfin] at h₁
  obtain ⟨x, hx⟩ := h₀.1
  have hz : ((cobordismFixedPlanarParam W.incomingProfile x, (g.val chordStart).1.2),
      (g.val chordStart).2) = g.val chordStart := by
    rw [hx]
  have hmem : ((cobordismFixedPlanarParam W.incomingProfile x, (g.val chordStart).1.2),
      (g.val chordStart).2) ∈ cobordismFixedBoundaryLower W.incomingProfile P' ∩
        cobordismFixedBoundaryUpper hR rest := by
    rw [hz]
    exact ⟨h₀, h₁⟩
  rcases ((W.incoming_incidence_with_remaining P' rest x _ _).mp hmem).1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · refine Or.inl ⟨hx.symm, ?_⟩
    rw [← hx, cobordismFixedPlanarParam_im]
    exact (W.torus_level_iff _).mpr rfl
  · refine Or.inr ⟨hx.symm, ?_⟩
    rw [← hx, cobordismFixedPlanarParam_im]
    exact (W.antidiagonal_level_iff _).mpr rfl

include hZero in
/-- Two incoming chords over different planar points start at the heights `0` and `8R·Im(rot)`, in either
order. -/
theorem incoming_cross_heights
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)}
    (hne : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1) :
    ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
      ((output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) := by
  rcases incoming_chord_start W hZero input with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;>
    rcases incoming_chord_start W hZero output with ⟨ho, ho'⟩ | ⟨ho, ho'⟩
  · exact absurd (hi.trans ho.symm) hne
  · exact Or.inl ⟨hi', ho'⟩
  · exact Or.inr ⟨ho', hi'⟩
  · exact absurd (hi.trans ho.symm) hne

end Incoming

section OutgoingGeneric

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {A : StripData (form D)} (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
  (hJ : ∀ (t : ℝ) (x : Target D),
    cobordismFixedBoundary_planarProjection (N := D → UnitSphere) (I := sphereProductModel D) x ∈
      NativeCylindricalDiagonal.exteriorRegion W →
    ∀ v : TangentSpace (Model D) x,
      mvfderiv (Model D)
        (cobordismFixedBoundary_planarProjection (N := D → UnitSphere) (I := sphereProductModel D)) x
        (A.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv (Model D)
          (cobordismFixedBoundary_planarProjection (N := D → UnitSphere) (I := sphereProductModel D)) x v)

include hZero hJ in
/-- Generic form of the outgoing classification: for a zero-Hamiltonian datum whose structure is
`Complex.I` on the planar projection over the exterior region, every outgoing strip has equal planar ends
(`NativeCylindricalDiagonal.outgoing_constant_projection`). -/
theorem samePlanarEnd_of_outgoing (P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (rest : Set (D → UnitSphere))
    {input output : HamiltonianChord A
      (cobordismFixedBoundaryLower W.outgoingProfile P') (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output) : SamePlanarEnd u := by
  have h := NativeCylindricalDiagonal.outgoing_constant_projection W P' rest A hZero hJ u
    (chordFinish, chordStart)
  change (input.val chordStart).1.1 = (output.val chordStart).1.1
  rw [← u.atInput chordStart]
  exact h

end OutgoingGeneric

section Outgoing

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
  {E : Type} [Fintype E] [DecidableEq E] {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {s : Finset E} {a : Dart E → Vec3}

/-- **No outgoing cross strip.** Every outgoing strip of every member of a retained family has equal planar
ends. -/
theorem outgoing_samePlanarEnd (F : ActualFamily W edge hRef upper hUpper s a)
    (b : HilbertParameters) (P' : Set (JainFirst.Pairwise.NativeCylindricalReindex.Compact edge))
    (rest : Set (JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart edge → UnitSphere))
    {input output : HamiltonianChord (F.data b)
      (cobordismFixedBoundaryLower W.outgoingProfile P') (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip (F.data b) input output) : SamePlanarEnd u := by
  have h := JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoing_constant_projection F b P' rest u
    (chordFinish, chordStart)
  change (input.val chordStart).1.1 = (output.val chordStart).1.1
  rw [← u.atInput chordStart]
  exact h

end Outgoing

end JainFirst.Unconditional.CylindricalRegularity.Cross
