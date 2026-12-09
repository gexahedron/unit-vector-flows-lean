module

public import JainFirst.Pairwise.HamiltonianImageContinuationWeights
public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
import all JainFirst.Floer.StripQuotientClass

/-!
# Compact autonomous weights in the original coefficient systems

Embedding an autonomous strip into continuation data preserves its literal
signed, labelled polygon class.  The ordinary-stage weight therefore agrees
with the already defined `stageContinuationWeight`.  On an enlarged native
end, the continuation weight below uses the original global end evaluation,
including the inverse-circulation sign of the outgoing end matrix.

The native quotient theorem identifies the same original end-matrix
coefficient, including the actual outgoing end. No equality between independent
mixed evaluations, new endpoint, regularity, finiteness or square-zero identity
is assumed. These are coefficient identities, not constructions of counted
continuation maps or homotopies. Existing block-gauge comparisons may rewrite
this equality without a new coefficient-normalization hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.CompactAutonomousWeights

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section Labelled

variable {E H M Z K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  [AddCommGroup Z] [CommRing K]

/-- Any retained labelled evaluation and character read the same original
class before and after the autonomous continuation embedding. -/
theorem evaluated_toContinuation
    (eval : PolygonClass (TopCat.of M) (stripLabels L₀ L₁) →ₗ[ℤ] Z)
    (χ : Multiplicative Z →* Kˣ)
    {x y : HamiltonianChord D L₀ L₁} (u : Strip D x y) :
    χ (Multiplicative.ofAdd (eval u.toContinuation.polygonClass)) =
      χ (Multiplicative.ofAdd (eval u.polygonClass)) := by
  rw [Strip.toContinuation_polygonClass]

end Labelled

section CompactEnds

variable {V E K : Type} [Fintype E] [DecidableEq E] [Field K]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E)

local notation "σ" => sphereProductForm (Dart E)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR hsmall edge i

/-- The original ordinary coefficient identity, for any actual stage datum;
this includes the protected split base and the zero-Hamiltonian final datum. -/
theorem ordinary_toContinuation {s : Finset E} {P : StripData σ}
    {x y : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    (u : Strip P x y) (f : E → Kˣ) :
    stageContinuationWeight G φ f u.toContinuation = stageStripWeight G φ f u :=
  stageContinuationWeight_toContinuation G φ u f

/-- Evaluate an actual compact continuation in the original enlarged end
coefficient system.  The minus sign is the one in `dEndNat`, not a newly
chosen normalization.  The index may be false or true. -/
def nativeEndContinuationExponent (i : Finset E × Bool)
    {D : ContinuationData σ} {input output : C(ChordInterval, Ambient E)}
    (u : ContinuationStrip D (fun _ ↦ G.vertexConstraint) (fun _ ↦ EndSup i)
      input output) : E → ℤ :=
  -nativeTraceEndPolygonDegrees G φ hR hsmall edge
    (nativeTraceEndPairClassMap G hR hsmall edge i u.polygonClass)

/-- The same original edge units specialize the actual continuation class. -/
def nativeEndContinuationWeight (i : Finset E × Bool) (f : E → Kˣ)
    {D : ContinuationData σ} {input output : C(ChordInterval, Ambient E)}
    (u : ContinuationStrip D (fun _ ↦ G.vertexConstraint) (fun _ ↦ EndSup i)
      input output) : Kˣ :=
  stripWeight f (nativeEndContinuationExponent G φ hR hsmall edge i u)

/-- The signed native end evaluation is unchanged on the literal strip. -/
theorem nativeEndContinuationExponent_toContinuation (i : Finset E × Bool)
    {P : StripData σ} {x y : HamiltonianChord P G.vertexConstraint (EndSup i)}
    (u : Strip P x y) :
    nativeEndContinuationExponent G φ hR hsmall edge i u.toContinuation =
      -nativeTraceEndPolygonDegrees G φ hR hsmall edge
        (nativeTraceEndPairClassMap G hR hsmall edge i u.polygonClass) := by
  rw [nativeEndContinuationExponent, Strip.toContinuation_polygonClass]

/-- The native compact end weight agrees before and after the autonomous
embedding, with the original inverse-circulation convention. -/
theorem nativeEndContinuationWeight_toContinuation (i : Finset E × Bool)
    {P : StripData σ} {x y : HamiltonianChord P G.vertexConstraint (EndSup i)}
    (u : Strip P x y) (f : E → Kˣ) :
    nativeEndContinuationWeight G φ hR hsmall edge i f u.toContinuation =
      stripWeight f (-nativeTraceEndPolygonDegrees G φ hR hsmall edge
        (nativeTraceEndPairClassMap G hR hsmall edge i u.polygonClass)) := by
  rw [nativeEndContinuationWeight, nativeEndContinuationExponent_toContinuation]

/-- This is exactly the coefficient of the original native end matrix on
the represented translation orbit, including the actual outgoing true end. -/
theorem nativeEndContinuationWeight_quotient (i : Finset E × Bool)
    {P : StripData σ} {x y : HamiltonianChord P G.vertexConstraint (EndSup i)}
    (u : Strip P x y) (hu : u.Nonstationary) (f : E → Kˣ) :
    nativeEndContinuationWeight G φ hR hsmall edge i f u.toContinuation =
      stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hsmall edge P i
        (Quotient.mk _ ⟨u, hu⟩)) := by
  rw [nativeEndContinuationWeight_toContinuation, nativeTraceEndModuliEvaluation,
    StripModuli.polygonClass_mk]

/-- A stationary original end strip has coefficient one, also when its
Hamiltonian chord is not a constant path.  No index normalization is used. -/
theorem nativeEndContinuationWeight_stationary (i : Finset E × Bool)
    {P : StripData σ} {x y : HamiltonianChord P G.vertexConstraint (EndSup i)}
    (u : Strip P x y) (hu : SplitProduct.StationaryStrip P u) (f : E → Kˣ) :
    nativeEndContinuationWeight G φ hR hsmall edge i f u.toContinuation = 1 := by
  rw [nativeEndContinuationWeight_toContinuation, stationaryStrip_polygonClass_zero u hu,
    map_zero, map_zero, neg_zero]
  simp [stripWeight]

end CompactEnds

end JainFirst.Pairwise.CompactAutonomousWeights
