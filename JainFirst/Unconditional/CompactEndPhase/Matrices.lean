module
public import JainFirst.Unconditional.CompactEndFrames.Translate

public import JainFirst.Unconditional.CompactCompositionFrames.Retained
public import JainFirst.Unconditional.MovingEndFrames.MapBounds

/-! The two translated exterior frames are fixed on their respective components. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactEndPhase
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (F : AmbientFlow C) (a b : C(ChordInterval × ChordInterval,D → UnitSphere))


open JainFirst.Unconditional.StageGluing.Frames.Transport (stripParameter_val_le endLeft endRight)
open JainFirst.Native.BlockG2 (lengthShift_stripParameter)

variable (U : Transports C a b) {L : ℝ} {Y : C(ChordInterval × ChordInterval,D → UnitSphere)}
  (Fr : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) Y)

theorem left_matrix (h : FollowsShift C F a b U L (L/2) Fr)
    (s t : ℝ) (hp : s - L ≤ -(L/2)-1) :
    stripMap Fr.matrix (s-L,t) = physicalMatrix (γ chordStart) F
      ((chordParameter t : ℝ),fun d ↦ stripMap (U.left d).matrix (s,t) *
        (endLeft (U.left d))ᵀ) := by
  obtain ⟨_,S,⟨M,hM,hS⟩,hFr⟩ := h
  rw [hFr,hS,stripMap_compactStripShift]
  let r := s - L + L/2
  let q := (stripParameter r,chordParameter t)
  change physicalMatrix (γ chordStart) F ((chordParameter t : ℝ),M q) = _
  apply congrArg (fun A : D → M₃ ↦ physicalMatrix (γ chordStart) F ((chordParameter t : ℝ),A))
  funext d
  have he : (q.1 : ℝ) ≤ stripParameter (-1) :=
    stripParameter_val_le.2 (by dsimp [r]; linarith)
  rw [hM.left d q he]
  simp only [q, lengthShift_stripParameter,show r + L/2 = s by dsimp [r]; ring]
  rfl

theorem right_matrix (h : FollowsShift C F a b U L (-(L/2)) Fr)
    (s t : ℝ) (hp : L/2 + 1 ≤ s + L) :
    stripMap Fr.matrix (s+L,t) = physicalMatrix (γ chordStart) F
      ((chordParameter t : ℝ),fun d ↦ stripMap (U.right d).matrix (s,t) *
        (endRight (U.right d))ᵀ) := by
  obtain ⟨_,S,⟨M,hM,hS⟩,hFr⟩ := h
  rw [hFr,hS,stripMap_compactStripShift]
  let r := s + L + -(L/2)
  let q := (stripParameter r,chordParameter t)
  change physicalMatrix (γ chordStart) F ((chordParameter t : ℝ),M q) = _
  apply congrArg (fun A : D → M₃ ↦ physicalMatrix (γ chordStart) F ((chordParameter t : ℝ),A))
  funext d
  have he : (stripParameter 1 : ℝ) ≤ q.1 :=
    stripParameter_val_le.2 (by dsimp [r]; linarith)
  rw [hM.right d q he]
  simp only [q, lengthShift_stripParameter,show r + -(L/2) = s by dsimp [r]; ring]
  rfl

end JainFirst.Unconditional.CompactEndPhase
