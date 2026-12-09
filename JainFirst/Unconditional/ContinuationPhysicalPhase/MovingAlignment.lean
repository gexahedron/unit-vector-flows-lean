module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment

/-!
# Exact exterior alignment of the retained moving continuation frames

For each sign and both original directions of the planar moving chart,
the endpoint point is read at the same signed translated strip coordinate
as in the paper. The actual sphere rotation fields have index Bool ⊕ D:
the two trace spheres and every original dart. Their retained constant
SO(3) factors cancel in relative rotations, so one endpoint anchor gives
one isometry on the whole exterior component window.

These conclusions concern any given original MovingFrames family. No
frame, endpoint, gauge, weight, source or tube radius is replaced. Neck
continuity is a separate property of the selected family.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "mid" => stripTransportMidpoint

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm IM Target}
  {K : ContinuationData form} {lower upper : ChordInterval → Set Target}
  {lowerBrane upperBrane : ChordInterval → BraneData IM Target}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set Target}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

section Negative

variable {input : C(ChordInterval, Target)}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- At the original exterior point, the negative preglue is literally
the same autonomous endpoint map. -/
theorem negative_moving_preglue_at_endPoint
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
theorem negative_moving_frame_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : z.1 - R ≤ -(R / 2) - 1) (d : Bool ⊕ D) :
    (T.field R hR).matrix d (negativeEndSquare R z) =
      stripMap (T.Tu d).matrix z *
        T.leftAlign R hR d := by
  have h := T.frame_beyond R hR d (negativeEndPoint R z)
    (negativeEndPoint_closed R hz) hplateau
  simpa only [negativeEndPoint, negativeEndSquare, sub_add_cancel] using h

/-- The same endpoint point has the same physical value at any two
original admissible negative necks. -/
theorem negative_moving_end_anchor_eq
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1) :
    negativeBreakingPreglue C w u R (negativeEndSquare R z₀) =
      negativeBreakingPreglue C w u S (negativeEndSquare S z₀) :=
  (negative_moving_preglue_at_endPoint T R hR z₀ hz₀ hR₀).trans
    (negative_moving_preglue_at_endPoint T S hS z₀ hz₀ hS₀).symm

/-- The relative exterior matrices agree exactly across negative necks.
The actual retained alignments cancel; their equality is not assumed. -/
theorem negative_moving_end_frame_ratio
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1) :
    ∀ d : Bool ⊕ D,
      (T.field S hS).matrix d (negativeEndSquare S z) *
          ((T.field S hS).matrix d (negativeEndSquare S z₀))ᵀ =
        (T.field R hR).matrix d (negativeEndSquare R z) *
          ((T.field R hR).matrix d (negativeEndSquare R z₀))ᵀ := by
  intro d
  rw [negative_moving_frame_at_endPoint T S hS z hz hSz d,
    negative_moving_frame_at_endPoint T S hS z₀ hz₀ hS₀ d,
    negative_moving_frame_at_endPoint T R hR z hz hRz d,
    negative_moving_frame_at_endPoint T R hR z₀ hz₀ hR₀ d]
  rw [rotation_rightFactor_ratio _ _ _
      (T.leftAlign_mem S hS d),
    rotation_rightFactor_ratio _ _ _
      (T.leftAlign_mem R hR d)]

/-- The constant isometry from the current negative model fibre to the
reference neck's model fibre, fixed by the same endpoint anchor. -/
def negativeMovingSphereComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :=
  rotationModelComparison (T.field R hR)
    (T.field S hS)
    (negativeEndSquare R z₀) (negativeEndSquare S z₀)

/-- The single anchor isometry intertwines the actual negative ambient
frames at every admitted exterior support point. -/
theorem negative_moving_sphere_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : z₀.1 - R ≤ -(R / 2) - 1)
    (hS₀ : z₀.1 - S ≤ -(S / 2) - 1)
    (hRz : z.1 - R ≤ -(R / 2) - 1)
    (hSz : z.1 - S ≤ -(S / 2) - 1)
    (v : Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :
    (T.field S hS).ambientFrame.matrix (negativeEndSquare S z)
        (negativeMovingSphereComparison T R S hR hS z₀ v) =
      (T.field R hR).ambientFrame.matrix (negativeEndSquare R z) v :=
  ambient_rotationModelComparison_of_ratio
    (T.field R hR) (T.field S hS)
    (negativeEndSquare R z₀) (negativeEndSquare S z₀)
    (negativeEndSquare R z) (negativeEndSquare S z)
    (congrArg sphereCoords (negative_moving_end_anchor_eq T R S hR hS z₀ hz₀ hR₀ hS₀))
    (negative_moving_end_frame_ratio T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz) v

end Negative

section Positive

variable {output : C(ChordInterval, Target)}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- At the original exterior point, the positive preglue is literally
the same autonomous endpoint map. -/
theorem positive_moving_preglue_at_endPoint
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
theorem positive_moving_frame_at_endPoint
    (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ Floer.closedStrip)
    (hplateau : R / 2 + 1 ≤ z.1 + R) (d : Bool ⊕ D) :
    (T.field R hR).matrix d (positiveEndSquare R z) =
      stripMap (T.Tu d).matrix z *
        T.rightAlign R hR d := by
  have h := T.frame_beyond R hR d (positiveEndPoint R z)
    (positiveEndPoint_closed R hz) hplateau
  simpa only [positiveEndPoint, positiveEndSquare, add_sub_cancel_right] using h

/-- The same endpoint point has the same physical value at any two
original admissible positive necks. -/
theorem positive_moving_end_anchor_eq
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ : Point) (hz₀ : z₀ ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S) :
    positiveBreakingPreglue C w u R (positiveEndSquare R z₀) =
      positiveBreakingPreglue C w u S (positiveEndSquare S z₀) :=
  (positive_moving_preglue_at_endPoint T R hR z₀ hz₀ hR₀).trans
    (positive_moving_preglue_at_endPoint T S hS z₀ hz₀ hS₀).symm

/-- The relative exterior matrices agree exactly across positive necks,
on the same original exterior support and with all alignments retained. -/
theorem positive_moving_end_frame_ratio
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S) :
    ∀ d : Bool ⊕ D,
      (T.field S hS).matrix d (positiveEndSquare S z) *
          ((T.field S hS).matrix d (positiveEndSquare S z₀))ᵀ =
        (T.field R hR).matrix d (positiveEndSquare R z) *
          ((T.field R hR).matrix d (positiveEndSquare R z₀))ᵀ := by
  intro d
  rw [positive_moving_frame_at_endPoint T S hS z hz hSz d,
    positive_moving_frame_at_endPoint T S hS z₀ hz₀ hS₀ d,
    positive_moving_frame_at_endPoint T R hR z hz hRz d,
    positive_moving_frame_at_endPoint T R hR z₀ hz₀ hR₀ d]
  rw [rotation_rightFactor_ratio _ _ _
      (T.rightAlign_mem S hS d),
    rotation_rightFactor_ratio _ _ _
      (T.rightAlign_mem R hR d)]

/-- The constant isometry from the current positive model fibre to the
reference neck's model fibre, fixed by the same endpoint anchor. -/
def positiveMovingSphereComparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S) (z₀ : Point) :
    (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] (Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :=
  rotationModelComparison (T.field R hR)
    (T.field S hS)
    (positiveEndSquare R z₀) (positiveEndSquare S z₀)

/-- The single anchor isometry intertwines the actual positive ambient
frames at every admitted exterior support point. -/
theorem positive_moving_sphere_comparison
    (R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (z₀ z : Point) (hz₀ : z₀ ∈ Floer.closedStrip) (hz : z ∈ Floer.closedStrip)
    (hR₀ : R / 2 + 1 ≤ z₀.1 + R)
    (hS₀ : S / 2 + 1 ≤ z₀.1 + S)
    (hRz : R / 2 + 1 ≤ z.1 + R)
    (hSz : S / 2 + 1 ≤ z.1 + S)
    (v : Bool ⊕ D → EuclideanSpace ℝ (Fin 2)) :
    (T.field S hS).ambientFrame.matrix (positiveEndSquare S z)
        (positiveMovingSphereComparison T R S hR hS z₀ v) =
      (T.field R hR).ambientFrame.matrix (positiveEndSquare R z) v :=
  ambient_rotationModelComparison_of_ratio
    (T.field R hR) (T.field S hS)
    (positiveEndSquare R z₀) (positiveEndSquare S z₀)
    (positiveEndSquare R z) (positiveEndSquare S z)
    (congrArg sphereCoords (positive_moving_end_anchor_eq T R S hR hS z₀ hz₀ hR₀ hS₀))
    (positive_moving_end_frame_ratio T R S hR hS z₀ z hz₀ hz hR₀ hS₀ hRz hSz) v

end Positive


end Moving

end JainFirst.Unconditional.ContinuationPhysicalPhase
