module

public import JainFirst.Pairwise.HamiltonianImageStripWeights
public import JainFirst.Floer.StripQuotientClass
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import all JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.Pairwise.HamiltonianImageStripWeights

/-!
# Native weighted counts in the final Hamiltonian frame

The endpoint gauge for actual strips descends to their literal translation
orbits. It compares the finite isolated counts on the two native carriers,
not artificially assigned weights on abstract finite sets. The lower brane
on the image is always the pullback along the actual time-one flow.

This is the same-Hamiltonian coordinate comparison. It does not construct
continuation between independently chosen Hamiltonians or almost complex data.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold BigOperators Classical

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}

variable {C : Type} [AddCommGroup C]
  {χ : CohomologyTwo (ModuleCat.of ℤ C) (TopCat.of M)}
  (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀) (ModuleCat.of ℤ C) χ)
  (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁) (ModuleCat.of ℤ C) χ)

/-- The actual integral brane evaluation on a native translation orbit. -/
def nativeBraneModuliEvaluation {D : StripData form}
    {x y : HamiltonianChord D L₀ L₁} (q : StripModuli x y) : C :=
  PolygonClass.evaluate (X := TopCat.of M) (stripLabels L₀ L₁)
    (stripBoundaryBranes β₀ β₁) q.polygonClass

/-- Fix one gauge simultaneously for every original chord. It is derived
from the actual Hamiltonian time-cylinder and the transported lower brane. -/
def chordFinalFrameCountGauge [SimplyConnectedSpace M] : HamiltonianChord P L₀ L₁ → C :=
  (exists_chordFinalFrameStrip_endpoint_gauge P hω β₀ β₁).choose

/-- The same gauge controls the labelled evaluations of every actual
unparametrized strip, including every isolated quotient point. -/
theorem chordFinalFrameModuli_evaluation [SimplyConnectedSpace M]
    {x y : HamiltonianChord P L₀ L₁} (q : StripModuli x y) :
    PolygonClass.evaluate (X := TopCat.of M)
        (stripLabels (chordFinalLower P L₀) L₁)
        (chordFinalFrameBranes P hω β₀ β₁)
        (chordFinalFrameModuliHomeomorph hω q).polygonClass -
      nativeBraneModuliEvaluation β₀ β₁ q =
        chordFinalFrameCountGauge P hω β₀ β₁ x - chordFinalFrameCountGauge P hω β₀ β₁ y := by
  induction q using Quotient.inductionOn with
  | h u =>
    rw [chordFinalFrameModuliHomeomorph_mk]
    exact (exists_chordFinalFrameStrip_endpoint_gauge P hω β₀ β₁).choose_spec u.val

variable {A : Type} [CommRing A]

/-- The native count, with coefficients obtained only after evaluating each
actual isolated strip class. -/
def nativeBraneIsolatedCount {D : StripData form} {x y : HamiltonianChord D L₀ L₁}
    [Fintype (SplitProduct.IsolatedStrip x y)] (weight : Multiplicative C →* Aˣ) : A :=
  ∑ q : SplitProduct.IsolatedStrip x y,
    (weight (Multiplicative.ofAdd (nativeBraneModuliEvaluation β₀ β₁ q.val)) : A)

/-- Counts of the actual final-frame isolated orbits, with the original
chords retained as labels. Finiteness is transported by the native
homeomorphism; no new enumeration of geometric solutions is supplied. -/
def chordFinalFrameIsolatedCount {x y : HamiltonianChord P L₀ L₁}
    [Fintype (SplitProduct.IsolatedStrip x y)] (weight : Multiplicative C →* Aˣ) : A := by
  letI : Fintype (SplitProduct.IsolatedStrip
      (chordFinalFrameChord P hω x) (chordFinalFrameChord P hω y)) :=
    Fintype.ofEquiv _ (chordFinalFrameIsolatedHomeomorph (P := P) hω).toEquiv
  exact ∑ q : SplitProduct.IsolatedStrip
      (chordFinalFrameChord P hω x) (chordFinalFrameChord P hω y),
    (weight (Multiplicative.ofAdd (PolygonClass.evaluate (X := TopCat.of M)
      (stripLabels (chordFinalLower P L₀) L₁)
      (chordFinalFrameBranes P hω β₀ β₁) q.val.polygonClass)) : A)

/-- The finite weighted native count changes by the one derived endpoint
unit. All geometric classes are those on the actual native carriers. -/
theorem chordFinalFrameIsolatedCount_eq [SimplyConnectedSpace M]
    {x y : HamiltonianChord P L₀ L₁} [Fintype (SplitProduct.IsolatedStrip x y)]
    (weight : Multiplicative C →* Aˣ) :
    chordFinalFrameIsolatedCount P hω β₀ β₁ (x := x) (y := y) weight =
      (weight (Multiplicative.ofAdd (chordFinalFrameCountGauge P hω β₀ β₁ x -
        chordFinalFrameCountGauge P hω β₀ β₁ y)) : A) *
      nativeBraneIsolatedCount β₀ β₁ (D := P) (x := x) (y := y) weight := by
  let e := (chordFinalFrameIsolatedHomeomorph (P := P) hω (input := x) (output := y)).toEquiv
  let : Fintype (SplitProduct.IsolatedStrip
      (chordFinalFrameChord P hω x) (chordFinalFrameChord P hω y)) := Fintype.ofEquiv _ e
  change (∑ q : SplitProduct.IsolatedStrip
      (chordFinalFrameChord P hω x) (chordFinalFrameChord P hω y),
    (weight (Multiplicative.ofAdd (PolygonClass.evaluate (X := TopCat.of M)
      (stripLabels (chordFinalLower P L₀) L₁)
      (chordFinalFrameBranes P hω β₀ β₁) q.val.polygonClass)) : A)) = _
  rw [← e.sum_comp]
  rw [nativeBraneIsolatedCount, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have he := chordFinalFrameModuli_evaluation P hω β₀ β₁ q.val
  have he' := (sub_eq_iff_eq_add).mp he
  change (weight (Multiplicative.ofAdd (PolygonClass.evaluate (X := TopCat.of M)
      (stripLabels (chordFinalLower P L₀) L₁)
      (chordFinalFrameBranes P hω β₀ β₁)
      (chordFinalFrameModuliHomeomorph hω q.val).polygonClass)) : A) = _
  rw [he', ofAdd_add, map_mul, Units.val_mul]

/-- Vanishing of each actual weighted count is unchanged by the
Hamiltonian frame. The endpoint multiplier is a unit. -/
theorem chordFinalFrameIsolatedCount_eq_zero_iff [SimplyConnectedSpace M]
    {x y : HamiltonianChord P L₀ L₁} [Fintype (SplitProduct.IsolatedStrip x y)]
    (weight : Multiplicative C →* Aˣ) :
    chordFinalFrameIsolatedCount P hω β₀ β₁ (x := x) (y := y) weight = 0 ↔
      nativeBraneIsolatedCount β₀ β₁ (D := P) (x := x) (y := y) weight = 0 := by
  rw [chordFinalFrameIsolatedCount_eq]
  exact Units.mul_right_eq_zero _

/-- The literal native count matrix, indexed by the original Hamiltonian
chords and formed from the actual finite isolated-strip carriers. -/
def nativeBraneCountMatrix
    (rigid : ∀ x y : HamiltonianChord P L₀ L₁, Fintype (SplitProduct.IsolatedStrip x y))
    (weight : Multiplicative C →* Aˣ) :
    Matrix (HamiltonianChord P L₀ L₁) (HamiltonianChord P L₀ L₁) A := fun y x ↦ by
  letI := rigid x y
  exact nativeBraneIsolatedCount β₀ β₁ (D := P) (x := x) (y := y) weight

/-- The actual final-frame count matrix, retaining the original chord
labels via the concrete final-frame chord equivalence. -/
def chordFinalFrameCountMatrix
    (rigid : ∀ x y : HamiltonianChord P L₀ L₁, Fintype (SplitProduct.IsolatedStrip x y))
    (weight : Multiplicative C →* Aˣ) :
    Matrix (HamiltonianChord P L₀ L₁) (HamiltonianChord P L₀ L₁) A := fun y x ↦ by
  letI := rigid x y
  exact chordFinalFrameIsolatedCount P hω β₀ β₁ (x := x) (y := y) weight

/-- Both matrices are formed from the native geometric classes. Their
diagonal conjugacy is a consequence, not a supplied identification of weights. -/
theorem chordFinalFrameCountMatrix_eq [SimplyConnectedSpace M]
    [Fintype (HamiltonianChord P L₀ L₁)]
    (rigid : ∀ x y : HamiltonianChord P L₀ L₁, Fintype (SplitProduct.IsolatedStrip x y))
    (weight : Multiplicative C →* Aˣ) :
    chordFinalFrameCountMatrix P hω β₀ β₁ rigid weight =
      Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd
        (-chordFinalFrameCountGauge P hω β₀ β₁ x)) : A)) *
      nativeBraneCountMatrix P β₀ β₁ rigid weight *
      Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd
        (chordFinalFrameCountGauge P hω β₀ β₁ x)) : A)) := by
  classical
  ext y x
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  let := rigid x y
  change chordFinalFrameIsolatedCount P hω β₀ β₁ (x := x) (y := y) weight =
    (weight (Multiplicative.ofAdd (-chordFinalFrameCountGauge P hω β₀ β₁ y)) : A) *
      nativeBraneIsolatedCount β₀ β₁ (D := P) (x := x) (y := y) weight *
      (weight (Multiplicative.ofAdd (chordFinalFrameCountGauge P hω β₀ β₁ x)) : A)
  rw [chordFinalFrameIsolatedCount_eq, sub_eq_add_neg, ofAdd_add,
    map_mul, Units.val_mul]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
/-- The two endpoint-gauge diagonal matrices really are mutual inverses,
with no nonvanishing hypothesis beyond the coefficient values being units. -/
theorem nativeBraneGaugeDiagonal_cancel
    [Fintype (HamiltonianChord P L₀ L₁)]
    (gauge : HamiltonianChord P L₀ L₁ → C) (weight : Multiplicative C →* Aˣ) :
    Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd (gauge x)) : A)) *
      Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd (-gauge x)) : A)) = 1 := by
  classical
  rw [Matrix.diagonal_mul_diagonal]
  have he : (fun x ↦ (weight (Multiplicative.ofAdd (gauge x)) : A) *
      (weight (Multiplicative.ofAdd (-gauge x)) : A)) = fun _ ↦ 1 := by
    funext x
    rw [← Units.val_mul, ← map_mul, ← ofAdd_add, add_neg_cancel]
    simp
  rw [he, Matrix.diagonal_one]

/-- The square of the native final-frame count matrix is the conjugate of
the original square. Thus changing this Hamiltonian frame neither creates
nor removes the curved-square identity used in the graph proof. -/
theorem chordFinalFrameCountMatrix_square [SimplyConnectedSpace M]
    [Fintype (HamiltonianChord P L₀ L₁)]
    (rigid : ∀ x y : HamiltonianChord P L₀ L₁, Fintype (SplitProduct.IsolatedStrip x y))
    (weight : Multiplicative C →* Aˣ) :
    chordFinalFrameCountMatrix P hω β₀ β₁ rigid weight *
        chordFinalFrameCountMatrix P hω β₀ β₁ rigid weight =
      Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd
        (-chordFinalFrameCountGauge P hω β₀ β₁ x)) : A)) *
      (nativeBraneCountMatrix P β₀ β₁ rigid weight *
        nativeBraneCountMatrix P β₀ β₁ rigid weight) *
      Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd
        (chordFinalFrameCountGauge P hω β₀ β₁ x)) : A)) := by
  classical
  let g := chordFinalFrameCountGauge P hω β₀ β₁
  let D := Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd (-g x)) : A))
  let U := Matrix.diagonal (fun x ↦ (weight (Multiplicative.ofAdd (g x)) : A))
  let B := nativeBraneCountMatrix P β₀ β₁ rigid weight
  have hU : U * D = 1 := nativeBraneGaugeDiagonal_cancel P g weight
  rw [chordFinalFrameCountMatrix_eq]
  calc
    (D * B * U) * (D * B * U) = D * B * (U * D) * B * U := by
      simp only [Matrix.mul_assoc]
    _ = D * (B * B) * U := by rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- A square-zero native differential stays square-zero on the actual
final-frame isolated carriers with their transported brane characters. -/
theorem chordFinalFrameCountMatrix_square_zero [SimplyConnectedSpace M]
    [Fintype (HamiltonianChord P L₀ L₁)]
    (rigid : ∀ x y : HamiltonianChord P L₀ L₁, Fintype (SplitProduct.IsolatedStrip x y))
    (weight : Multiplicative C →* Aˣ)
    (hsquare : nativeBraneCountMatrix P β₀ β₁ rigid weight *
      nativeBraneCountMatrix P β₀ β₁ rigid weight = 0) :
    chordFinalFrameCountMatrix P hω β₀ β₁ rigid weight *
      chordFinalFrameCountMatrix P hω β₀ β₁ rigid weight = 0 := by
  rw [chordFinalFrameCountMatrix_square, hsquare, Matrix.mul_zero, Matrix.zero_mul]

end JainFirst.Floer.V4
