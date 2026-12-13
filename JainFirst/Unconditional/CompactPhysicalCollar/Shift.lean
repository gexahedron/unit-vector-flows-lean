module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Signs
import all JainFirst.Floer.StripDomain

/-! Use a single pair of certified transports to frame all sufficiently long collars. -/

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

theorem shifted_frames
    (ha : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap b) S₀)
    (he : ∀ t, a (chordFinish,t) = γ t) (hf : ∀ t, b (chordStart,t) = γ t)
    (hBa : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap a w)) S₀ z‖ ≤ B)
    (hBb : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap b w)) S₀ z‖ ≤ B)
    (Y : ℝ → C(Square,Target)) (v : ℝ → ℝ)
    (hy : ∀ᶠ L in atTop, Y L = compactStripShift (v L) (splice C a b (L/2))) :
    ∃ (U : Transports C a b) (Bp Bf : ℝ), ∀ᶠ L in atTop,
      (∀ z ∈ S₀, ‖fderivWithin ℝ (incl ∘ stripMap (Y L)) S₀ z‖ ≤ Bp) ∧
      ∃ H : Fr (Y L), FollowsShift C F a b U L (v L) H ∧
        (∀ q, cobordismFixedBoundaryFeature incl (Y L) H.matrix q ∈ F.features (c₀)) ∧
        ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap H.matrix) S₀ z‖ ≤ Bf := by
  obtain ⟨Ba,hBa⟩ := hBa
  obtain ⟨Bb,hBb⟩ := hBb
  obtain ⟨U,Bp,Bf,_,_,hu⟩ := retained_frames C F a b ha hb he hf (Ba := Ba) (Bb := Bb) hBa hBb
  refine ⟨U,Bp,Bf,?_⟩
  have hd : Tendsto (fun L : ℝ ↦ L / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hy,hd.eventually hu] with L h hU
  obtain ⟨hp,S,hs,ht,hf⟩ := hU
  exact translate_frame C F a b U (R := L) hp S hs ht hf (v L) (Y L) h

end JainFirst.Unconditional.CompactPhysicalCollar
