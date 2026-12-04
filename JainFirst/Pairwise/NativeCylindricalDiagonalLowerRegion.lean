module

public import JainFirst.Pairwise.NativeCylindricalDiagonalActual
public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingFrozenPlanar

/-! Incoming planar rigidity needs holomorphic projection below and near the
lower graph, not in every part of the cylindrical exterior. -/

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
private theorem supported_lower_graph {σ : ℝ → ℝ} {P' : Set (Pair × N)}
    {x : M} (hx : x ∈ cobordismFixedBoundaryLower σ P') :
    (π x).im = σ (π x).re := by
  rcases hx.1 with ⟨r, hr⟩
  change x.1.1.im = σ x.1.1.re
  rw [← hr]
  rfl

private theorem supported_zero_projected_hamiltonian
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
  {V : Set ℂ} (hV : IsOpen V)
  (hBelow : ∀ {z : ℂ}, z.im < W.incomingProfile z.re → z ∈ V)
  (hJ : ∀ (t : ℝ) (x : CobordismFixedBoundaryAmbient N),
    cobordismFixedBoundary_planarProjection (N := N) (I := I) x ∈ V →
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

include hZero hV hBelow hJ in
/-- The native equation and literal incoming trace geometry force the
entire original compactified strip above its constructed lower graph. -/
theorem incoming_image_above_of_lowerRegion :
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
      exact (supported_lower_graph (I := I) output.property.1).ge)
    (fun t ↦ by
      change W.incomingProfile (u.map (chordFinish, t)).1.1.re ≤
        (u.map (chordFinish, t)).1.1.im
      rw [hi t]
      exact (supported_lower_graph (I := I) input.property.1).ge)
    (fun a ↦ supported_lower_graph (I := I) (u.atLower a))
    (fun a ha ↦ incoming_trace_forbidden_height W (u.atUpper a).1 ha)
    (fun z hz hbad ↦ projectedMap_analyticAt π u hV hJ
      (fun t x _ ↦ supported_zero_projected_hamiltonian A hZero t x) hz
      (hBelow hbad))

include hZero hV hBelow hJ in
/-- Splitting only on an open lower region is sufficient for the whole
same-ended strip to stay in its actual incoming planar fibre. -/
theorem incoming_same_end_constant_projection_of_lowerRegion
    (hGraph : ∀ {z : ℂ}, z.im = W.incomingProfile z.re → z ∈ V)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 :=
  native_same_end_constant_projection π u (incomingProfile_differentiable W)
    hV (fun _ hz ↦ hGraph hz)
    (fun _ hx ↦ supported_lower_graph (I := I) hx) hJ
    (fun t x _ ↦ supported_zero_projected_hamiltonian A hZero t x)
    (Or.inl (incoming_image_above_of_lowerRegion W P' rest A hZero hV hBelow hJ u)) he

include hZero in
/-- The selected incoming graph-clear perturbation preserves whole-strip
diagonal rigidity if the reference projects complex-linearly on the frozen
lower region. No projection hypothesis is imposed inside the active box. -/
theorem incoming_same_end_constant_projection_of_graphClear
    (a : ℝ) (base : StripData form)
    (hFreeze : ∀ (t : ℝ) (x : M),
      (t,x) ∉ cobordismFixedBoundary_upperGraphClearWindow N W.C W.B W.H a →
      A.complexStructure.tangentEndomorphism (t,x) = base.complexStructure.tangentEndomorphism (t,x))
    (hBase : ∀ (t : ℝ) (x : M), π x ∈
        cobordismFixedBoundary_incomingFrozenPlanar W.incomingProfile W.B W.H →
      ∀ v : TangentSpace IM x,
        mvfderiv IM π x (base.complexStructure.tangentEndomorphism (t,x) v) =
          Complex.I * mvfderiv IM π x v)
    (he : (input.val chordStart).1.1.re = (output.val chordStart).1.1.re) :
    ∀ q, (u.map q).1.1 = (output.val chordStart).1.1 := by
  let U := cobordismFixedBoundary_incomingFrozenPlanar W.incomingProfile W.B W.H
  have hU : IsOpen U := isOpen_cobordismFixedBoundary_incomingFrozenPlanar
    (incomingProfile_differentiable W).continuous W.B W.H
  have hBelow' : ∀ {z : ℂ}, z.im < W.incomingProfile z.re → z ∈ U :=
    fun h ↦ mem_cobordismFixedBoundary_incomingFrozenPlanar_of_le W.band_lt_H h.le
  have hSplit : ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace IM x,
      mvfderiv IM π x (A.complexStructure.tangentEndomorphism (t,x) v) =
        Complex.I * mvfderiv IM π x v := by
    intro t x hx v
    have hc : (t,x) ∉ closure
        (cobordismFixedBoundary_upperGraphClearWindow N W.C W.B W.H a) :=
      cobordismFixedBoundary_upperGraphClearWindow_avoids_frozenPlanar
        (σ := W.incomingProfile) (fun _ hx' ↦
          cylindricalTestProfile_right W.H (-W.C-2) (by linarith)) hx
    rw [hFreeze t x (fun h ↦ hc (subset_closure h))]
    exact hBase t x hx v
  exact incoming_same_end_constant_projection_of_lowerRegion W P' rest A hZero
    hU hBelow' hSplit u
    (fun h ↦ mem_cobordismFixedBoundary_incomingFrozenPlanar_of_le W.band_lt_H h.le) he

end Incoming

end JainFirst.Pairwise.NativeCylindricalDiagonal
