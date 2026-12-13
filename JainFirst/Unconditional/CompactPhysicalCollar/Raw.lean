module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
import all JainFirst.Floer.StripDomain

/-! The physical matrix of any translated splice uses the same raw transports for all lengths. -/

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


def rawAt (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ)
    (q : ℝ × Point) (d : D) : M₃ :=
  spliceFrame (rawPt (c₀ d)) (unitOrtho (c₀ d))
    (jointSpliceInput (straightOf Y) κ U.left U.right (c₀) d q)

def matrixAt (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ) (q : ℝ × Point) :=
  physicalMatrix (c₀) F (q.2.2,rawAt C a b U Y κ q)

theorem physical_matrix (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ)
    (L : ℝ) (S : Fr (Y L)) (h : FollowsShift C F a b U L (-κ L) S)
    (z : Point) (hz : z ∈ S₀) :
    stripMap S.matrix z = matrixAt C F a b U Y κ (L,z) := by
  obtain ⟨hy,H,⟨M,hm,hM⟩,hS⟩ := h
  rw [hS,hM,stripMap_compactStripShift]
  let w := (z.1 + -κ L,z.2)
  change physicalMatrix (c₀) F ((chordParameter z.2 : ℝ),stripMap M w) = _
  have hw : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  rw [hw]
  refine congrArg (fun N ↦ physicalMatrix (c₀) F (z.2,N)) ?_
  funext d
  rw [hm.raw,show 2 * (L / 2) = L by ring]
  unfold rawAt
  refine congrArg (spliceFrame (rawPt (c₀ d)) (unitOrtho (c₀ d))) ?_
  have hpt : stripMap (C.straightC (Y L)) z =
      stripMap (C.straightC (splice C a b (L/2))) w := by
    change C.back (chordParameter z.2 : ℝ) (stripMap (Y L) z) =
      C.back (chordParameter z.2 : ℝ) (stripMap (splice C a b (L/2)) w)
    rw [hy,stripMap_compactStripShift]
  simp only [jointSpliceInput,hpt,sub_zero]
  simp only [w,sub_eq_add_neg]

end JainFirst.Unconditional.CompactPhysicalCollar
