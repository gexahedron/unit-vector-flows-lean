module

public import JainFirst.Pairwise.NativeCylindricalEndWeightedImage
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The exact full-carrier gauge transports degree fibres and inverse weights.
Only coefficientwise finiteness is needed for completed Laurent support; finite
chords do not imply finiteness of the entire isolated strip carrier. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "U(" i ")" => nativeTraceEndUpperSupport hR hsmall e i

/-- The actual inverse-circulation convention reverses the additive gauge sign. -/
theorem nativeTraceEndGlobalModuli_inverseExponent
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord (I := Iₛ) (M := Ambient E) (form := σ) P G.vertexConstraint U(i)} (q : StripModuli x y) :
    -nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i
        (chordFinalFrameModuliHomeomorph (I := Iₛ) (P := P) hω q) =
      -nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q +
        (-nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i x +
          nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i y) := by
  have h := nativeTraceEndGlobalModuli_evaluation G φ hR hsmall e (P := P) i q
  calc
    _ = -nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q -
      (nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i
          (chordFinalFrameModuliHomeomorph (I := Iₛ) (P := P) hω q) -
        nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q) := by abel
    _ = _ := by rw [h]; abel

/-- Every multiplicative specialization has the derived generator-unit
conjugacy on every actual quotient, with the correct inverse-weight sign. -/
theorem nativeTraceEndGlobalModuli_weight
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord (I := Iₛ) (M := Ambient E) (form := σ) P G.vertexConstraint U(i)} {A : Type} [CommGroup A]
    (weight : Multiplicative (E → ℤ) →* A) (q : StripModuli x y) :
    weight (Multiplicative.ofAdd
      (-nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i
        (chordFinalFrameModuliHomeomorph (I := Iₛ) (P := P) hω q))) =
      weight (Multiplicative.ofAdd (-nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i x)) *
      weight (Multiplicative.ofAdd (-nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q)) *
      weight (Multiplicative.ofAdd (nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i y)) := by
  rw [nativeTraceEndGlobalModuli_inverseExponent]
  simp only [ofAdd_add, map_mul]
  ac_rfl

def nativeTraceEndGlobalDegreeShift
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord (I := Iₛ) (M := Ambient E) (form := σ) P G.vertexConstraint U(i)} : ℤ :=
  (∑ f : E, nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i x f) -
    ∑ f : E, nativeTraceEndGlobalGauge G φ hR hsmall e (P := P) i y f

/-- The Laurent total degree shifts by one integer depending only on the
same original input/output chords, never on a moving strip. -/
theorem nativeTraceEndGlobalIsolated_totalDegree
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord (I := Iₛ) (M := Ambient E) (form := σ) P G.vertexConstraint U(i)} (q : SplitProduct.IsolatedStrip x y) :
    (∑ f : E, nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i
      (chordFinalFrameIsolatedHomeomorph (I := Iₛ) (P := P) hω q).val f) =
      (∑ f : E, nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q.val f) +
        nativeTraceEndGlobalDegreeShift G φ hR hsmall e (P := P) i (x := x) (y := y) := by
  have h := congrArg (fun z : E → ℤ ↦ ∑ f : E, z f)
    (nativeTraceEndGlobalIsolated_evaluation G φ hR hsmall e (P := P) i q)
  simp only [Pi.sub_apply, Finset.sum_sub_distrib] at h
  unfold nativeTraceEndGlobalDegreeShift
  omega

/-- Complete actual degree fibres are equivalent. No global isolated-carrier
Fintype, index filter or compactification premise is inserted. -/
def nativeTraceEndGlobalDegreeFibreEquiv
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord (I := Iₛ) (M := Ambient E) (form := σ) P G.vertexConstraint U(i)} (n : ℤ) :
    {q : SplitProduct.IsolatedStrip x y //
      (∑ f : E, nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q.val f) = n} ≃
    {q : SplitProduct.IsolatedStrip (chordFinalFrameChord (I := Iₛ) P hω x) (chordFinalFrameChord (I := Iₛ) P hω y) //
      (∑ f : E, nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i q.val f) =
        n + nativeTraceEndGlobalDegreeShift G φ hR hsmall e (P := P) i (x := x) (y := y)} :=
  (chordFinalFrameIsolatedHomeomorph (I := Iₛ) (P := P) hω).toEquiv.subtypeEquiv (fun q ↦ by
    change (∑ f : E, nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q.val f) = n ↔
      (∑ f : E, nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i
        (chordFinalFrameIsolatedHomeomorph (I := Iₛ) (P := P) hω q).val f) =
          n + nativeTraceEndGlobalDegreeShift G φ hR hsmall e (P := P) i (x := x) (y := y)
    rw [nativeTraceEndGlobalIsolated_totalDegree G φ hR hsmall e (P := P) i q]
    omega)

/-- Finiteness of each individual Laurent degree fibre is transported exactly. -/
theorem nativeTraceEndGlobalDegreeFibre_finite_iff
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord (I := Iₛ) (M := Ambient E) (form := σ) P G.vertexConstraint U(i)} (n : ℤ) :
    Finite {q : SplitProduct.IsolatedStrip x y //
      (∑ f : E, nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q.val f) = n} ↔
    Finite {q : SplitProduct.IsolatedStrip (chordFinalFrameChord (I := Iₛ) P hω x) (chordFinalFrameChord (I := Iₛ) P hω y) //
      (∑ f : E, nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i q.val f) =
        n + nativeTraceEndGlobalDegreeShift G φ hR hsmall e (P := P) i (x := x) (y := y)} :=
  (nativeTraceEndGlobalDegreeFibreEquiv G φ hR hsmall e (P := P) i (x := x) (y := y) n).finite_iff

/-- An actual lower support bound transports by that same fixed degree shift. -/
theorem nativeTraceEndGlobalDegree_lowerBound
    (P : StripData (I := Iₛ) (M := Ambient E) σ) (i : Finset E × Bool)
    {x y : HamiltonianChord (I := Iₛ) (M := Ambient E) (form := σ) P G.vertexConstraint U(i)} (N : ℤ)
    (hN : ∀ q : SplitProduct.IsolatedStrip x y,
      N ≤ ∑ f : E, nativeTraceEndModuliEvaluation G φ hR hsmall e (P := P) i q.val f) :
    ∀ q : SplitProduct.IsolatedStrip (chordFinalFrameChord (I := Iₛ) P hω x) (chordFinalFrameChord (I := Iₛ) P hω y),
      N + nativeTraceEndGlobalDegreeShift G φ hR hsmall e (P := P) i (x := x) (y := y) ≤
        ∑ f : E, nativeTraceEndImageModuliEvaluation G φ hR hsmall e (P := P) i q.val f := by
  intro q
  let r := (chordFinalFrameIsolatedHomeomorph (I := Iₛ) (P := P) hω).symm q
  have h := nativeTraceEndGlobalIsolated_totalDegree G φ hR hsmall e (P := P) i r
  rw [(chordFinalFrameIsolatedHomeomorph (I := Iₛ) (P := P) hω).apply_symm_apply q] at h
  rw [h]
  simpa only [add_comm] using add_le_add_right (hN r)
    (nativeTraceEndGlobalDegreeShift G φ hR hsmall e (P := P) i (x := x) (y := y))

end JainFirst.Pairwise.GraphCoefficients
