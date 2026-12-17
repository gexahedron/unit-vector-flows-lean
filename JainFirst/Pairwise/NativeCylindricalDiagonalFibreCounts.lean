module

public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreWeights

/-!
# Actual cylindrical weighted end-count equalities

These consumers discharge the fibre-confinement premise from the original
native equation and the constructed incoming/outgoing trace geometry. With
one common labelled evaluation restricted to the end, the original finite
isolated-strip count equals its compact-end count. No planar image bound,
strip-space equivalence, class comparison or weight identity is assumed.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff BigOperators

namespace JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

open Floer Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (P' : Set ((UnitSphere × UnitSphere) × N)) (rest : Set N)
  {formN : SmoothTwoForm I N} (A : StripData (ambientForm formN)) (B : StripData (compactForm formN))
  (hA : ∀ t p, A.hamiltonian (t, p) = 0)
  (hB : ∀ t p, B.hamiltonian (t, p) = 0)
  (hπ : ∀ (t : ℝ) (p : CobordismFixedBoundaryAmbient N),
    cobordismFixedBoundary_planarProjection (N := N) (I := I) p ∈ exteriorRegion W →
    ∀ v : TangentSpace (ModelWithCorners.prod Iₜ I) p,
      mvfderiv (ModelWithCorners.prod Iₜ I)
        (cobordismFixedBoundary_planarProjection (N := N) (I := I)) p
        (A.complexStructure.tangentEndomorphism (t, p) v) =
        Complex.I * mvfderiv (ModelWithCorners.prod Iₜ I)
          (cobordismFixedBoundary_planarProjection (N := N) (I := I)) p v)
  {Z K : Type} [AddCommGroup Z] [CommRing K]

section Outgoing

variable
  (hEnd : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism
        (t, compactInsertion (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing) p)
        ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))
  {a b : HamiltonianChord B P'
    (compactUpper hR rest (cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing))}
  (e : PolygonClass (TopCat.of (CobordismFixedBoundaryAmbient N))
    (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

local notation "ia" => insertChord hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB a
local notation "ib" => insertChord hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB b

include hπ hEnd in
/-- The complete original outgoing weighted isolated count is its actual
compact-end count, with the common evaluation restricted geometrically. -/
theorem outgoing_weighted_count [Fintype (IsolatedStrip a b)] [Fintype (IsolatedStrip ia ib)] :
    (∑ q : IsolatedStrip ia ib, (χ (Multiplicative.ofAdd (e q.val.polygonClass)) : K)) =
      ∑ q : IsolatedStrip a b,
        (χ (Multiplicative.ofAdd
          ((restrictedEvaluation hR W.outgoingProfile W.outgoingCrossing P' rest e)
            q.val.polygonClass)) : K) :=
  isolated_weighted_count hR W.outgoingProfile W.outgoingCrossing P' rest A B hA hB hEnd
    (outgoing_all_constant W P' rest A B hA hB hπ) e χ

include hπ hEnd in
/-- The original ambient outgoing count requires only finiteness of the
compact-end carrier: the derived geometric correspondence supplies its
ambient finite enumeration. -/
def outgoingWeightedCount [Fintype (IsolatedStrip a b)] : K :=
  letI := Fintype.ofEquiv (IsolatedStrip a b)
    (outgoingIsolatedStripHomeomorph W P' rest A B hA hB hπ hEnd).toEquiv
  ∑ q : IsolatedStrip ia ib, (χ (Multiplicative.ofAdd (e q.val.polygonClass)) : K)

/-- Compact-end finiteness alone defines the original outgoing count and
proves its equality with the end count carrying the restricted evaluation. -/
theorem outgoingWeightedCount_eq [Fintype (IsolatedStrip a b)] :
    outgoingWeightedCount W P' rest A B hA hB hπ hEnd (a := a) (b := b) e χ =
      ∑ q : IsolatedStrip a b,
        (χ (Multiplicative.ofAdd
          ((restrictedEvaluation hR W.outgoingProfile W.outgoingCrossing P' rest e)
            q.val.polygonClass)) : K) := by
  let := Fintype.ofEquiv (IsolatedStrip a b)
    (outgoingIsolatedStripHomeomorph W P' rest A B hA hB hπ hEnd).toEquiv
  exact outgoing_weighted_count W P' rest A B hA hB hπ hEnd e χ

end Outgoing

section Incoming

variable (x : ℝ)
  (hEnd : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism
        (t, compactInsertion (cobordismFixedPlanarParam W.incomingProfile x) p)
        ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))
  {a b : HamiltonianChord B P'
    (compactUpper hR rest (cobordismFixedPlanarParam W.incomingProfile x))}
  (e : PolygonClass (TopCat.of (CobordismFixedBoundaryAmbient N))
    (stripLabels (cobordismFixedBoundaryLower W.incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest)) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

local notation "ia" => insertChord hR W.incomingProfile x P' rest A B hA hB a
local notation "ib" => insertChord hR W.incomingProfile x P' rest A B hA hB b

include hπ hEnd in
/-- Each original incoming diagonal weighted count is its actual compact
end count. At the two constructed crossings the upper end is exactly the
full torus or full antidiagonal, with all remaining factors unchanged. -/
theorem incoming_weighted_diagonal_count
    [Fintype (IsolatedStrip a b)] [Fintype (IsolatedStrip ia ib)] :
    (∑ q : IsolatedStrip ia ib, (χ (Multiplicative.ofAdd (e q.val.polygonClass)) : K)) =
      ∑ q : IsolatedStrip a b,
        (χ (Multiplicative.ofAdd
          ((restrictedEvaluation hR W.incomingProfile x P' rest e) q.val.polygonClass)) : K) :=
  isolated_weighted_count hR W.incomingProfile x P' rest A B hA hB hEnd
    (incoming_all_constant W P' rest A B hA hB hπ x) e χ

include hπ hEnd in
/-- The original incoming diagonal count, whose ambient finite enumeration
is derived from the compact end rather than assumed separately. -/
def incomingDiagonalWeightedCount [Fintype (IsolatedStrip a b)] : K :=
  letI := Fintype.ofEquiv (IsolatedStrip a b)
    (incomingIsolatedStripHomeomorph W P' rest A B hA hB hπ x hEnd).toEquiv
  ∑ q : IsolatedStrip ia ib, (χ (Multiplicative.ofAdd (e q.val.polygonClass)) : K)

/-- Finiteness of the native compact-end isolated strips suffices for the
original incoming diagonal weighted count equality. -/
theorem incomingDiagonalWeightedCount_eq [Fintype (IsolatedStrip a b)] :
    incomingDiagonalWeightedCount W P' rest A B hA hB hπ x hEnd (a := a) (b := b) e χ =
      ∑ q : IsolatedStrip a b,
        (χ (Multiplicative.ofAdd
          ((restrictedEvaluation hR W.incomingProfile x P' rest e)
            q.val.polygonClass)) : K) := by
  let := Fintype.ofEquiv (IsolatedStrip a b)
    (incomingIsolatedStripHomeomorph W P' rest A B hA hB hπ x hEnd).toEquiv
  exact incoming_weighted_diagonal_count W P' rest A B hA hB hπ x hEnd e χ

end Incoming

end JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre
