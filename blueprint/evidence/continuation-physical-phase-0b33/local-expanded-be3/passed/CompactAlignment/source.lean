module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment
public import JainFirst.Unconditional.StageGluing.Frames.Transport.FrameAlgebra

/-!
# Exact exterior alignment of the retained compact continuation frames

For the negative breaking the endpoint point z is read at z-(R,0); for
the positive breaking it is read at z+(R,0). At every point beyond the
original splice, the retained preglue is the original endpoint map.

The O3 exterior formula expresses each rotation matrix as one fixed
endpoint matrix times its neck-dependent constant alignment. The
orthogonality of that alignment cancels it in the ratio of two exterior
matrices. Thus one anchor determines the same fibre comparison on the
entire exterior region. No frame, endpoint, tube radius or source is
reselected.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (mul_transpose_self_of_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] assemblyJetProper

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The physical point of a negative preglue corresponding to endpoint z. -/
def negativeEndPoint (R : ℝ) (z : Point) : Point := (z.1 - R, z.2)

/-- The physical point of a positive preglue corresponding to endpoint z. -/
def positiveEndPoint (R : ℝ) (z : Point) : Point := (z.1 + R, z.2)

/-- Its literal compactified-strip coordinate. -/
def negativeEndSquare (R : ℝ) (z : Point) : Square :=
  (stripParameter (z.1 - R), chordParameter z.2)

/-- Its literal compactified-strip coordinate. -/
def positiveEndSquare (R : ℝ) (z : Point) : Square :=
  (stripParameter (z.1 + R), chordParameter z.2)

/-- The negative endpoint uses exactly the phase convention z-(R,0). -/
theorem negativeEndPoint_eq_sub (R : ℝ) (z : Point) :
    z - (R, 0) = negativeEndPoint R z :=
  Prod.ext rfl (sub_zero z.2)

/-- The positive endpoint uses exactly the phase convention z-(-R,0). -/
theorem positiveEndPoint_eq_sub (R : ℝ) (z : Point) :
    z - (-R, 0) = positiveEndPoint R z := by
  ext <;> simp [positiveEndPoint]

theorem negativeEndPoint_closed (R : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    negativeEndPoint R z ∈ Floer.closedStrip := hz

theorem positiveEndPoint_closed (R : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    positiveEndPoint R z ∈ Floer.closedStrip := hz

/-- A common right orthogonal factor cancels in an exact frame ratio. -/
theorem rotation_rightFactor_ratio (A B Q : M₃) (hQ : Q ∈ SO₃) :
    (A * Q) * (B * Q)ᵀ = A * Bᵀ := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q Qᵀ Bᵀ, mul_transpose_self_of_mem hQ, Matrix.one_mul]

section Compact

variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeCompactFrames lowerBrane upperBrane δ C w u)

/-- At the original exterior point, the negative preglue is literally
the same autonomous endpoint map. -/
theorem negative_preglue_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R ≤ -(R / 2) - 1) :
    negativeBreakingPreglue C w u R (negativeEndSquare R z) = stripMap u.map z := by
  have h := (T.preglue_at.at_length R hR).beyond
    (negativeEndPoint R z) (negativeEndPoint_closed R hz) hplateau
  have hshift : negativeEndPoint R z + (R, 0) = z := by
    ext <;> simp [negativeEndPoint]
  rw [hshift] at h
  exact h

/-- The actual negative rotation matrix is the fixed endpoint matrix
times its retained constant alignment. -/
theorem negative_frame_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R ≤ -(R / 2) - 1) (d : D) :
    (T.spliced.field R (T.spliced_le R hR)).matrix d (negativeEndSquare R z) =
      (T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix z) *
        T.spliced.leftAlign R (T.spliced_le R hR) d := by
  have h := T.frame_beyond R hR d (negativeEndPoint R z)
    (negativeEndPoint_closed R hz) hplateau
  simpa only [negativeEndPoint, negativeEndSquare, sub_add_cancel] using h

/-- The same endpoint point has the same physical value at any two
original admissible negative necks. -/
theorem negative_end_anchor_eq
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1) :
    negativeBreakingPreglue C w u R (negativeEndSquare R z₀) =
      negativeBreakingPreglue C w u S (negativeEndSquare S z₀) :=
  (negative_preglue_at_endPoint T R hR z₀ hz₀ hR₀).trans
    (negative_preglue_at_endPoint T S hS z₀ hz₀ hS₀).symm

/-- The relative exterior matrices agree exactly across negative necks.
The actual retained alignments cancel; their equality is not assumed. -/
theorem negative_end_frame_ratio
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1) :
    ∀ d : D,
      (T.spliced.field S (T.spliced_le S hS)).matrix d (negativeEndSquare S z) *
          ((T.spliced.field S (T.spliced_le S hS)).matrix d (negativeEndSquare S z₀))ᵀ =
        (T.spliced.field R (T.spliced_le R hR)).matrix d (negativeEndSquare R z) *
          ((T.spliced.field R (T.spliced_le R hR)).matrix d (negativeEndSquare R z₀))ᵀ := by
  intro d
  rw [negative_frame_at_endPoint T S hS z hz hSz d,
    negative_frame_at_endPoint T S hS z₀ hz₀ hS₀ d,
    negative_frame_at_endPoint T R hR z hz hRz d,
    negative_frame_at_endPoint T R hR z₀ hz₀ hR₀ d]
  rw [rotation_rightFactor_ratio _ _ _
      (T.spliced.leftAlign_mem S (T.spliced_le S hS) d),
    rotation_rightFactor_ratio _ _ _
      (T.spliced.leftAlign_mem R (T.spliced_le R hR) d)]

/-- The constant isometry from the current negative model fibre to the
reference neck's model fibre, fixed by the same endpoint anchor. -/
def negativeEndComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    (D → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (D → EuclideanSpace ℝ (Fin 2)) :=
  rotationModelComparison (T.spliced.field R (T.spliced_le R hR))
    (T.spliced.field S (T.spliced_le S hS))
    (negativeEndSquare R z₀) (negativeEndSquare S z₀)

/-- The single anchor isometry intertwines the actual negative ambient
frames at every admitted exterior support point. -/
theorem negative_end_ambient_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1)
    (v : D → EuclideanSpace ℝ (Fin 2)) :
    (T.spliced.field S (T.spliced_le S hS)).ambientFrame.matrix (negativeEndSquare S z)
        (negativeEndComparison T R S hR hS z₀ v) =
      (T.spliced.field R (T.spliced_le R hR)).ambientFrame.matrix (negativeEndSquare R z) v :=
  ambient_rotationModelComparison_of_ratio
    (T.spliced.field R (T.spliced_le R hR)) (T.spliced.field S (T.spliced_le S hS))
    (negativeEndSquare R z₀) (negativeEndSquare S z₀)
    (negativeEndSquare R z) (negativeEndSquare S z)
    (negative_end_anchor_eq T R S hR hS z₀ hz₀ hR₀ hS₀)
    (negative_end_frame_ratio T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz) v

end Negative

section Positive

variable {output : C(ChordInterval, D → UnitSphere)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveCompactFrames lowerBrane upperBrane δ C w u)

/-- At the original exterior point, the positive preglue is literally
the same autonomous endpoint map. -/
theorem positive_preglue_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : R / 2 + 1 ≤ z.1 + R) :
    positiveBreakingPreglue C w u R (positiveEndSquare R z) = stripMap u.map z := by
  have h := (T.preglue_at.at_length R hR).beyond
    (positiveEndPoint R z) (positiveEndPoint_closed R hz) hplateau
  have hshift : positiveEndPoint R z - (R, 0) = z := by
    ext <;> simp [positiveEndPoint]
  rw [hshift] at h
  exact h

/-- The actual positive rotation matrix is the fixed endpoint matrix
times its retained constant alignment. -/
theorem positive_frame_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : R / 2 + 1 ≤ z.1 + R) (d : D) :
    (T.spliced.field R (T.spliced_le R hR)).matrix d (positiveEndSquare R z) =
      (T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix z) *
        T.spliced.rightAlign R (T.spliced_le R hR) d := by
  have h := T.frame_beyond R hR d (positiveEndPoint R z)
    (positiveEndPoint_closed R hz) hplateau
  simpa only [positiveEndPoint, positiveEndSquare, add_sub_cancel_right] using h

/-- The same endpoint point has the same physical value at any two
original admissible positive necks. -/
theorem positive_end_anchor_eq
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S) :
    positiveBreakingPreglue C w u R (positiveEndSquare R z₀) =
      positiveBreakingPreglue C w u S (positiveEndSquare S z₀) :=
  (positive_preglue_at_endPoint T R hR z₀ hz₀ hR₀).trans
    (positive_preglue_at_endPoint T S hS z₀ hz₀ hS₀).symm

/-- The relative exterior matrices agree exactly across positive necks,
on the same original exterior support and with all alignments retained. -/
theorem positive_end_frame_ratio
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S) :
    ∀ d : D,
      (T.spliced.field S (T.spliced_le S hS)).matrix d (positiveEndSquare S z) *
          ((T.spliced.field S (T.spliced_le S hS)).matrix d (positiveEndSquare S z₀))ᵀ =
        (T.spliced.field R (T.spliced_le R hR)).matrix d (positiveEndSquare R z) *
          ((T.spliced.field R (T.spliced_le R hR)).matrix d (positiveEndSquare R z₀))ᵀ := by
  intro d
  rw [positive_frame_at_endPoint T S hS z hz hSz d,
    positive_frame_at_endPoint T S hS z₀ hz₀ hS₀ d,
    positive_frame_at_endPoint T R hR z hz hRz d,
    positive_frame_at_endPoint T R hR z₀ hz₀ hR₀ d]
  rw [rotation_rightFactor_ratio _ _ _
      (T.spliced.rightAlign_mem S (T.spliced_le S hS) d),
    rotation_rightFactor_ratio _ _ _
      (T.spliced.rightAlign_mem R (T.spliced_le R hR) d)]

/-- The constant isometry from the current positive model fibre to the
reference neck's model fibre, fixed by the same endpoint anchor. -/
def positiveEndComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    (D → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (D → EuclideanSpace ℝ (Fin 2)) :=
  rotationModelComparison (T.spliced.field R (T.spliced_le R hR))
    (T.spliced.field S (T.spliced_le S hS))
    (positiveEndSquare R z₀) (positiveEndSquare S z₀)

/-- The single anchor isometry intertwines the actual positive ambient
frames at every admitted exterior support point. -/
theorem positive_end_ambient_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S)
    (v : D → EuclideanSpace ℝ (Fin 2)) :
    (T.spliced.field S (T.spliced_le S hS)).ambientFrame.matrix (positiveEndSquare S z)
        (positiveEndComparison T R S hR hS z₀ v) =
      (T.spliced.field R (T.spliced_le R hR)).ambientFrame.matrix (positiveEndSquare R z) v :=
  ambient_rotationModelComparison_of_ratio
    (T.spliced.field R (T.spliced_le R hR)) (T.spliced.field S (T.spliced_le S hS))
    (positiveEndSquare R z₀) (positiveEndSquare S z₀)
    (positiveEndSquare R z) (positiveEndSquare S z)
    (positive_end_anchor_eq T R S hR hS z₀ hz₀ hR₀ hS₀)
    (positive_end_frame_ratio T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz) v

end Positive

end Compact

end JainFirst.Unconditional.ContinuationPhysicalPhase
