module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Exterior
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-! Identify both exterior matrices for any shift of the same centered frame. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalCollar
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option Elab.async false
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

open StageGluing.Frames.Transport ContinuationEquationContinuity
  CompactEndPhase

variable (U : Transports C a b)
local notation "c₀" => γ chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m
local notation "seam" => (fun r ↦ C.straightC (splice C a b (r / 2)))
local notation "straightOf" Y:max => (fun r : ℝ ↦ C.straightC (Y r))

local notation "Raw" => D → Fin 3 → ℝ
local notation "Rot" => D → M₃
local notation "Amb" => D → Vec3

theorem left_exterior {L v s : ℝ} {Y : C(Square,Target)} (H : Fr Y)
    (h : FollowsShift C F a b U L v H)
    (hs : v + L/2 = s) {z : Point} (hz : z ∈ S₀) (hfar : z.1 + v ≤ -1)
    (hp : stripMap Y z = stripMap a (z.1 + s,z.2)) :
    stripMap (cobordismFixedBoundaryFeature incl Y H.matrix) z =
      exterior C F ((fun d ↦ (endLeft (U.left d))ᵀ),z.2,
        stripMap (straightTransportFeatures C a ⟨U.left⟩) (z.1 + s,z.2)) := by
  apply exterior_eq C F a ⟨U.left⟩ Y H.matrix (fun d ↦ (endLeft (U.left d))ᵀ) s hz hp
  obtain ⟨_,S,⟨M,hM,hS⟩,hFr⟩ := h
  rw [hFr,hS,stripMap_compactStripShift]
  let q := (stripParameter (z.1 + v),chordParameter z.2)
  change physicalMatrix (c₀) F ((chordParameter z.2 : ℝ),M q) = _
  rw [show (chordParameter z.2 : ℝ) = z.2 from congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  refine congrArg (fun N ↦ physicalMatrix (c₀) F (z.2,N)) ?_
  funext d
  have he : (q.1 : ℝ) ≤ stripParameter (-1) := stripParameter_val_le.2 hfar
  rw [hM.left d q he]
  simp only [q,lengthShift_stripParameter,show z.1 + v + L/2 = z.1 + s by linarith]
  rfl

theorem right_exterior {L v s : ℝ} {Y : C(Square,Target)} (H : Fr Y)
    (h : FollowsShift C F a b U L v H)
    (hs : v + -(L/2) = s) {z : Point} (hz : z ∈ S₀) (hfar : 1 ≤ z.1 + v)
    (hp : stripMap Y z = stripMap b (z.1 + s,z.2)) :
    stripMap (cobordismFixedBoundaryFeature incl Y H.matrix) z =
      exterior C F ((fun d ↦ (endRight (U.right d))ᵀ),z.2,
        stripMap (straightTransportFeatures C b ⟨U.right⟩) (z.1 + s,z.2)) := by
  apply exterior_eq C F b ⟨U.right⟩ Y H.matrix (fun d ↦ (endRight (U.right d))ᵀ) s hz hp
  obtain ⟨_,S,⟨M,hM,hS⟩,hFr⟩ := h
  rw [hFr,hS,stripMap_compactStripShift]
  let q := (stripParameter (z.1 + v),chordParameter z.2)
  change physicalMatrix (c₀) F ((chordParameter z.2 : ℝ),M q) = _
  rw [show (chordParameter z.2 : ℝ) = z.2 from congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  refine congrArg (fun N ↦ physicalMatrix (c₀) F (z.2,N)) ?_
  funext d
  have he : (stripParameter 1 : ℝ) ≤ q.1 := stripParameter_val_le.2 hfar
  rw [hM.right d q he]
  simp only [q,lengthShift_stripParameter,show z.1 + v + -(L/2) = z.1 + s by linarith]
  rfl


end JainFirst.Unconditional.CompactPhysicalCollar
