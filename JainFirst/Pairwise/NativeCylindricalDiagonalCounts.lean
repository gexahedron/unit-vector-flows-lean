module

public import JainFirst.Pairwise.NativeCylindricalDiagonalActual
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Pairwise.StageCountsCore
public import Mathlib.Data.Matrix.Mul

/-!
# Cylindrical count directions on the original native carriers

Native strips have input at positive infinity and output at negative
infinity. A raw native matrix therefore puts the negative end in its row.
The paper puts the positive end in its row. The count adapters below use the
same original isolated strip carrier and exactly the same weight, and prove
that the two matrices are transposes.

For the actual constructed incoming curve, the forbidden negative-torus to
positive-antidiagonal fibre is empty before imposing index or regularity.
Consequently every weighted isolated count in that block vanishes. The two
matrix readbacks explicitly place this zero in their respective positions.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff BigOperators

namespace JainFirst.Pairwise.NativeCylindricalDiagonal

open Floer Floer.SplitProduct GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section CountDirections

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {K : Type} [AddCommMonoid K]
  (rigid : ∀ a b : HamiltonianChord A L₀ L₁, Fintype (IsolatedStrip a b))
  (weight : ∀ {a b : HamiltonianChord A L₀ L₁}, IsolatedStrip a b → K)

/-- Raw native rows are negative ends and columns are positive ends. -/
def nativeIsolatedMatrix : Matrix (HamiltonianChord A L₀ L₁) (HamiltonianChord A L₀ L₁) K :=
  fun negative positive ↦
    letI := rigid positive negative
    ∑ q : IsolatedStrip positive negative, weight q

/-- Paper rows are positive ends and columns are negative ends. Every
summand is the same original native isolated strip with the same weight. -/
def increasingIsolatedMatrix : Matrix (HamiltonianChord A L₀ L₁) (HamiltonianChord A L₀ L₁) K :=
  fun positive negative ↦
    letI := rigid positive negative
    ∑ q : IsolatedStrip positive negative, weight q

theorem increasingIsolatedMatrix_eq_transpose :
    increasingIsolatedMatrix rigid weight = (nativeIsolatedMatrix rigid weight).transpose := rfl

theorem increasingIsolatedMatrix_eq_zero_iff :
    increasingIsolatedMatrix rigid weight = 0 ↔ nativeIsolatedMatrix rigid weight = 0 := by
  rw [increasingIsolatedMatrix_eq_transpose]
  constructor
  · intro h
    simpa using congrArg Matrix.transpose h
  · intro h
    rw [h]
    rfl

end CountDirections

section ExistingStageCounts

variable {V E : Type} [Fintype E] {G : Graph V E} {s : Finset E}
  (C : StageCounts G s) (f : E → JainFirst.Pairwise.Kˣ)

/-- The existing stage count, read in the paper's negative-to-positive
direction, without changing its native carrier or exponent. -/
def stageIncreasingMatrix : Matrix C.Gen C.Gen JainFirst.Pairwise.K :=
  fun positive negative ↦
    ∑ q : IsolatedStrip positive negative, (stripWeight f (C.exponent q) : JainFirst.Pairwise.K)

theorem stageIncreasingMatrix_eq_transpose :
    stageIncreasingMatrix C f = (C.matrix f).transpose := rfl

theorem stageIncreasingMatrix_eq_zero_iff :
    stageIncreasingMatrix C f = 0 ↔ C.matrix f = 0 := by
  rw [stageIncreasingMatrix_eq_transpose]
  constructor
  · intro h
    simpa using congrArg Matrix.transpose h
  · intro h
    rw [h]
    rfl

end ExistingStageCounts

section Incoming

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "π" => cobordismFixedBoundary_planarProjection (N := N) (I := I)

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

local notation "Chord" => HamiltonianChord A
  (cobordismFixedBoundaryLower W.incomingProfile P') (cobordismFixedBoundaryUpper hR rest)

variable {positive negative : HamiltonianChord A
    (cobordismFixedBoundaryLower W.incomingProfile P') (cobordismFixedBoundaryUpper hR rest)}
  (hnegative : (negative.val chordStart).1.1.re = W.torusCrossing)
  (hpositive : (positive.val chordStart).1.1.re = W.antidiagonalCrossing)

include hZero hJ hnegative hpositive in
/-- The complete original isolated fibre in the forbidden paper direction
is empty; no regularity or index selection is required. -/
theorem incoming_forbidden_isolated_empty : IsEmpty (IsolatedStrip positive negative) := by
  let := incoming_torus_to_antidiagonal_empty W P' rest A hZero hJ hnegative hpositive
  refine ⟨fun q ↦ ?_⟩
  obtain ⟨u, _⟩ := Quotient.exists_rep q.val
  exact isEmptyElim u.val

include hZero hJ hnegative hpositive in
/-- Every finite weighted count in the forbidden incoming fibre vanishes,
for the original isolated quotient and arbitrary coefficient weights. -/
theorem incoming_forbidden_weighted_count_zero {K : Type} [AddCommMonoid K]
    [Fintype (IsolatedStrip positive negative)] (weight : IsolatedStrip positive negative → K) :
    ∑ q : IsolatedStrip positive negative, weight q = 0 := by
  let := incoming_forbidden_isolated_empty W P' rest A hZero hJ hnegative hpositive
  simp

include hZero hJ hnegative hpositive in
/-- In the raw native matrix, the forbidden entry has negative torus
row and positive antidiagonal column. -/
theorem incoming_native_forbidden_entry {K : Type} [AddCommMonoid K]
    (rigid : ∀ a b : Chord, Fintype (IsolatedStrip a b))
    (weight : ∀ {a b : Chord}, IsolatedStrip a b → K) :
    nativeIsolatedMatrix rigid weight negative positive = 0 := by
  let := rigid positive negative
  exact incoming_forbidden_weighted_count_zero W P' rest A hZero hJ
    hnegative hpositive weight

include hZero hJ hnegative hpositive in
/-- In the paper's matrix, the same forbidden carrier has positive
antidiagonal row and negative torus column. -/
theorem incoming_paper_forbidden_entry {K : Type} [AddCommMonoid K]
    (rigid : ∀ a b : Chord, Fintype (IsolatedStrip a b))
    (weight : ∀ {a b : Chord}, IsolatedStrip a b → K) :
    increasingIsolatedMatrix rigid weight positive negative = 0 := by
  exact incoming_native_forbidden_entry W P' rest A hZero hJ
    hnegative hpositive rigid weight

end Incoming

end JainFirst.Pairwise.NativeCylindricalDiagonal
