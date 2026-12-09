module

public import JainFirst.Pairwise.NativeCylindricalDiagonalGeometry
public import JainFirst.Pairwise.NativeCylindricalDiagonalExclusion
public import JainFirst.Pairwise.NativeCylindricalDiagonalRigidity
public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFreeVisit

/-!
# Actual cylindrical strips: triangular order and diagonal rigidity

The lower brane is the constructed incoming or outgoing graph times the
literal remaining brane. The upper brane is the full completed cylindrical
trace times the remaining factors. From the zero Hamiltonian and projection
splitting outside the concrete central rectangle, the original strip equation
proves the one-sided image exclusions, boundary monotonicity, incoming order,
and constant planar projection for the outgoing and same-incoming-end fibres.

No planar exclusion, projected equation, monotonicity, constant interval,
end-coordinate classification, or constant projection is assumed. The common
projection-preserving regular datum is still a separate construction.

The paper reads arrows from the negative end to the positive end. Native
`Strip A input output` puts `output` at the negative end and `input` at the
positive end; the public order and empty-fibre statements retain that exact
convention and explicitly read back both compactified ends.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeCylindricalDiagonal

open Floer GraphTrace NativePlanarProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "π" => cobordismFixedBoundary_planarProjection (N := N) (I := I)

omit [IsManifold I ∞ N] in
private theorem actual_lower_graph {σ : ℝ → ℝ} {P' : Set (Pair × N)}
    {x : M} (hx : x ∈ cobordismFixedBoundaryLower σ P') :
    (π x).im = σ (π x).re := by
  rcases hx.1 with ⟨r, hr⟩
  change x.1.1.im = σ x.1.1.re
  rw [← hr]
  rfl

private theorem actual_projected_hamiltonian_zero
    {form : SmoothTwoForm IM M} (A : StripData form)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) (t : ℝ) (x : M) :
    mvfderiv IM π x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x) = 0 := by
  rw [funext (hZero t), SmoothTwoForm.hamiltonianVectorField_const,
    Pi.zero_apply, map_zero]

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (P' : Set (Pair × N)) (rest : Set N)
  {form : SmoothTwoForm (ModelWithCorners.prod Iₜ I) (CobordismFixedBoundaryAmbient N)}
  (A : StripData form)
  (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
  (hJ : ∀ (t : ℝ) (x : CobordismFixedBoundaryAmbient N),
    cobordismFixedBoundary_planarProjection (N := N) (I := I) x ∈ exteriorRegion W →
    ∀ v : TangentSpace (ModelWithCorners.prod Iₜ I) x,
      mvfderiv (ModelWithCorners.prod Iₜ I)
        (cobordismFixedBoundary_planarProjection (N := N) (I := I)) x
        (A.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv (ModelWithCorners.prod Iₜ I)
          (cobordismFixedBoundary_planarProjection (N := N) (I := I)) x v)

section Incoming

variable {input output : HamiltonianChord A
    (cobordismFixedBoundaryLower W.incomingProfile P')
    (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)

include hZero hJ in
/-- The native equation and literal incoming trace geometry force the
entire original compactified strip above its constructed lower graph. -/
theorem incoming_image_above :
    ∀ p, W.incomingProfile (u.map p).1.1.re ≤ (u.map p).1.1.im := by
  classical
  obtain ⟨ho, hi⟩ := cobordismFixedBoundary_actual_end_faces hR
    W.incomingProfile P' rest A hZero u
  exact compactified_graph_le_im (projectedMap π u)
    (incomingProfile_differentiable W).continuous (incomingProfile_antitone W)
    {0, 8 * R * horizontalTraceRotation.im}
    (fun t ↦ by
      change W.incomingProfile (u.map (chordStart, t)).1.1.re ≤
        (u.map (chordStart, t)).1.1.im
      rw [ho t]
      exact (actual_lower_graph (I := I) output.property.1).ge)
    (fun t ↦ by
      change W.incomingProfile (u.map (chordFinish, t)).1.1.re ≤
        (u.map (chordFinish, t)).1.1.im
      rw [hi t]
      exact (actual_lower_graph (I := I) input.property.1).ge)
    (fun a ↦ actual_lower_graph (I := I) (u.atLower a))
    (fun a ha ↦ incoming_trace_forbidden_height W (u.atUpper a).1 ha)
    (fun z hz hbad ↦ projectedMap_analyticAt π u (exteriorRegion_isOpen W) hJ
      (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x) hz
      (below_incoming_exterior W hbad))

include hZero hJ in
/-- Monotonicity of the actual lower boundary is derived from the native
equation and the constructed incoming geometry. -/
theorem incoming_boundary_monotone :
    Monotone (fun s : ℝ ↦ (u.map (stripParameter s, chordStart)).1.1.re) :=
  native_lower_graph_monotone π u (incomingProfile_differentiable W)
    (exteriorRegion_isOpen W) (incomingGraph_exterior W)
    (fun a ↦ actual_lower_graph (I := I) (u.atLower a))
    (incoming_image_above W P' rest A hZero hJ u) hJ
    (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x)

include hZero hJ u in
/-- In the native naming convention, the negative end is `output` and
the positive end is `input`. The incoming planar coordinate increases. -/
theorem incoming_end_order :
    (output.val chordStart).1.1.re ≤ (input.val chordStart).1.1.re :=
  native_projected_end_order π u (incomingProfile_differentiable W)
    (exteriorRegion_isOpen W) (incomingGraph_exterior W)
    (fun _ hx ↦ actual_lower_graph (I := I) hx) hJ
    (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x)
    (incoming_image_above W P' rest A hZero hJ u)

include hZero hJ in
/-- Explicit compactification readback: the paper's negative end has
coordinate at most the paper's positive end. -/
theorem incoming_negative_le_positive :
    (u.map (chordStart, chordStart)).1.1.re ≤
      (u.map (chordFinish, chordStart)).1.1.re := by
  simpa only [u.atOutput, u.atInput] using incoming_end_order W P' rest A hZero hJ u

include hZero hJ in
/-- Equal incoming end fibres force a constant interval on the original
lower boundary, without any monotonicity or exclusion premise. -/
theorem incoming_same_end_lower_constant
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ a, (u.map (a, chordStart)).1.1 = (output.val chordStart).1.1 :=
  native_same_end_lower_constant π u (incomingProfile_differentiable W)
    (exteriorRegion_isOpen W) (incomingGraph_exterior W)
    (fun _ hx ↦ actual_lower_graph (I := I) hx) hJ
    (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x)
    (Or.inl (incoming_image_above W P' rest A hZero hJ u)) he

include hZero hJ in
/-- The whole original strip in either diagonal incoming block lies in
its actual end fibre. This includes both asymptotic faces and both edges. -/
theorem incoming_same_end_constant_projection
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ p, (u.map p).1.1 = (output.val chordStart).1.1 :=
  native_same_end_constant_projection π u (incomingProfile_differentiable W)
    (exteriorRegion_isOpen W) (incomingGraph_exterior W)
    (fun _ hx ↦ actual_lower_graph (I := I) hx) hJ
    (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x)
    (Or.inl (incoming_image_above W P' rest A hZero hJ u)) he

include hZero in
/-- Every complete original incoming chord lies at one of the two
constructed end-generator coordinates. No reduced chord carrier is used. -/
theorem incoming_chord_crossing
    (c : HamiltonianChord A (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) :
    (c.val chordStart).1.1.re = W.torusCrossing ∨
      (c.val chordStart).1.1.re = W.antidiagonalCrossing := by
  have hp := c.property.2.1
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero c chordFinish] at hp
  rcases c.property.1.1 with ⟨r, hr⟩
  have hc := (W.incoming_incidence r (c.val chordStart).1.2).mp
    (show (cobordismFixedPlanarParam W.incomingProfile r, (c.val chordStart).1.2) ∈
      cylindricalTrace hR by simpa only [hr] using hp.1)
  have hre : (c.val chordStart).1.1.re = r := by
    simpa using congrArg Complex.re hr.symm
  exact hc.elim (fun h ↦ Or.inl (hre.trans h.1)) (fun h ↦ Or.inr (hre.trans h.1))

include hZero hJ in
/-- A paper arrow from the negative torus end to the positive antidiagonal
end is impossible. The native fibre arguments are intentionally reversed. -/
theorem incoming_torus_to_antidiagonal_empty
    (hnegative : (output.val chordStart).1.1.re = W.torusCrossing)
    (hpositive : (input.val chordStart).1.1.re = W.antidiagonalCrossing) :
    IsEmpty (Strip A input output) := by
  refine ⟨fun v ↦ ?_⟩
  have h := incoming_end_order W P' rest A hZero hJ v
  rw [hnegative, hpositive] at h
  exact (not_le_of_gt W.incoming_crossing_order) h

end Incoming

section Outgoing

variable {input output : HamiltonianChord A
    (cobordismFixedBoundaryLower W.outgoingProfile P')
    (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)

include hZero hJ in
/-- The actual outgoing strip image lies below its constructed lower
graph, by the original native equation and literal trace geometry. -/
theorem outgoing_image_below :
    ∀ p, (u.map p).1.1.im ≤ W.outgoingProfile (u.map p).1.1.re := by
  classical
  obtain ⟨ho, hi⟩ := cobordismFixedBoundary_actual_end_faces hR
    W.outgoingProfile P' rest A hZero u
  exact compactified_im_le_graph (projectedMap π u)
    (outgoingProfile_differentiable W).continuous (outgoingProfile_antitone W)
    {-4 * R * horizontalTraceRotation.im}
    (fun t ↦ by
      change (u.map (chordStart, t)).1.1.im ≤
        W.outgoingProfile (u.map (chordStart, t)).1.1.re
      rw [ho t]
      exact (actual_lower_graph (I := I) output.property.1).le)
    (fun t ↦ by
      change (u.map (chordFinish, t)).1.1.im ≤
        W.outgoingProfile (u.map (chordFinish, t)).1.1.re
      rw [hi t]
      exact (actual_lower_graph (I := I) input.property.1).le)
    (fun a ↦ actual_lower_graph (I := I) (u.atLower a))
    (fun a ha ↦ outgoing_trace_forbidden_height W (u.atUpper a).1 ha)
    (fun z hz hbad ↦ projectedMap_analyticAt π u (exteriorRegion_isOpen W) hJ
      (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x) hz
      (above_outgoing_exterior W hbad))

include hZero hJ in
/-- The opposite one-sided sign makes the outgoing boundary antitone. -/
theorem outgoing_boundary_antitone :
    Antitone (fun s : ℝ ↦ (u.map (stripParameter s, chordStart)).1.1.re) :=
  native_lower_graph_antitone π u (outgoingProfile_differentiable W)
    (exteriorRegion_isOpen W) (outgoingGraph_exterior W)
    (fun a ↦ actual_lower_graph (I := I) (u.atLower a))
    (outgoing_image_below W P' rest A hZero hJ u) hJ
    (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x)

include hZero in
/-- Every complete original outgoing chord has the unique constructed
outgoing crossing coordinate. -/
theorem outgoing_chord_crossing
    (c : HamiltonianChord A (cobordismFixedBoundaryLower W.outgoingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) :
    (c.val chordStart).1.1.re = W.outgoingCrossing := by
  have hp := c.property.2.1
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero c chordFinish] at hp
  rcases c.property.1.1 with ⟨r, hr⟩
  have hc := (W.outgoing_incidence r (c.val chordStart).1.2).mp
    (show (cobordismFixedPlanarParam W.outgoingProfile r, (c.val chordStart).1.2) ∈
      cylindricalTrace hR by simpa only [hr] using hp.1)
  have hre : (c.val chordStart).1.1.re = r := by
    simpa using congrArg Complex.re hr.symm
  exact hre.trans hc.1

include hZero hJ in
/-- Every actual outgoing strip has constant planar projection. The
equality of its end coordinates follows from the actual chord incidence. -/
theorem outgoing_constant_projection :
    ∀ p, (u.map p).1.1 = (output.val chordStart).1.1 := by
  apply native_same_end_constant_projection π u (outgoingProfile_differentiable W)
    (exteriorRegion_isOpen W) (outgoingGraph_exterior W)
    (fun _ hx ↦ actual_lower_graph (I := I) hx) hJ
    (fun t x _ ↦ actual_projected_hamiltonian_zero A hZero t x)
    (Or.inr (outgoing_image_below W P' rest A hZero hJ u))
  exact (outgoing_chord_crossing W P' rest A hZero input).trans
    (outgoing_chord_crossing W P' rest A hZero output).symm

include hZero hJ in
/-- The outgoing planar value is the exact constructed end fibre, for
every point of every complete original outgoing strip. -/
theorem outgoing_projection_eq_crossing :
    ∀ p, (u.map p).1.1 =
      (⟨W.outgoingCrossing, -4 * R * horizontalTraceRotation.im⟩ : ℂ) := by
  intro p
  rw [outgoing_constant_projection W P' rest A hZero hJ u p]
  apply Complex.ext (outgoing_chord_crossing W P' rest A hZero output)
  have hl := actual_lower_graph (I := I) output.property.1
  change (output.val chordStart).1.1.im =
    W.outgoingProfile (output.val chordStart).1.1.re at hl
  rw [hl, outgoing_chord_crossing W P' rest A hZero output]
  exact (W.outgoing_level_iff W.outgoingCrossing).mpr rfl

end Outgoing

end JainFirst.Pairwise.NativeCylindricalDiagonal
