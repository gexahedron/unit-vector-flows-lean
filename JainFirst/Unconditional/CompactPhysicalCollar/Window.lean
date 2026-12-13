module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Joint
import all JainFirst.Floer.StripDomain

/-! On sufficiently long necks the raw matrix formula stays in its smooth domain. -/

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

theorem eventually_valid (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ)
    (he : ∀ t, a (chordFinish,t) = γ t) (hf : ∀ t, b (chordStart,t) = γ t)
    (hn : ∀ᶠ L in atTop, NeckSplice (C.straightC (Y L)) (C.straightC a)
      (C.straightC b) L (κ L))
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop, ∀ z ∈ S₀, |z.1 - κ L| ≤ 1 →
      dist (stripMap (C.straightC (Y L)) z) (c₀) ≤ η) :
    ∀ᶠ L in atTop, validInput C a b U Y κ L := by
  have hF (d : D) : SpliceFixed (U.left d) (U.right d) (c₀ d) (unitOrtho (c₀ d)) := by
    refine spliceFixed_of_ends (U.left d) (U.right d) (fun t ↦ ?_) (fun t ↦ ?_)
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (a (chordFinish, t)) d = _
      rw [he, C.back_chord]
    · rw [stripSphereCoordinate_apply_eq]
      change C.back (t : ℝ) (b (chordStart, t)) d = _
      rw [hf, C.back_chord]
  choose η hη R hW using fun d : D ↦ exists_window_control (hF d) one_pos
  have hl := eventually_all.2 (fun d ↦ hc (η d) (hη d))
  have hr : ∀ᶠ L : ℝ in atTop, ∀ d, R d ≤ L / 2 :=
    eventually_all.2 fun d ↦ (eventually_ge_atTop (2 * R d)).mono fun L hL ↦ by linarith
  filter_upwards [hn,hl,hr] with L hN hclose hL
  intro d z hz
  have hG := (hW d (neckSpliceData hN d) (by rw [neckSpliceData_R]; exact hL d)
    (neckSpliceData_close hN d (hclose d))).1
  rw [← jointSpliceInput_eq (straightOf Y) κ U.left U.right (c₀) hN d z]
  exact SpliceData.input_mem_spliceOpen hG _

end JainFirst.Unconditional.CompactPhysicalCollar
