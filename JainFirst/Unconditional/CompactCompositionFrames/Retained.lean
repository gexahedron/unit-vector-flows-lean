module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.CompactCompositionFrames.MatrixJets
public import JainFirst.Unconditional.CompactCompositionFrames.Transports
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-! Use one pair of certified transports for every long neck. The matrix of the returned ambient frame is specified on the entire strip. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactCompositionFrames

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

/-- The two certified transports are chosen before the length. -/
structure Transports where
  left : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC a) d)
  right : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC b) d)
  left_certified : ∀ d,
    SphereStripCertifiedTails (stripSphereCoordinate (C.straightC a) d) (left d).matrix
  right_certified : ∀ d,
    SphereStripCertifiedTails (stripSphereCoordinate (C.straightC b) d) (right d).matrix

/-- At every length the same transports give the two exterior formulas and
the interpolating rotation in the common chart. -/
def Follows (U : Transports C a b) (T : ℝ)
    (Fr : CobordismFixedBoundaryAmbientFrame incl (splice C a b T)) : Prop :=
  ∃ M : C(Square,D → M₃), RawLaws U.left U.right (γ chordStart)
    (fun t ↦ C.straightC (splice C a b t)) T M ∧
    Fr.matrix = matrixField (γ chordStart) F M

theorem retained_frames
    (ha : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap b) S₀)
    (he : ∀ t, a (chordFinish,t) = γ t) (hf : ∀ t, b (chordStart,t) = γ t)
    {Ba Bb : ℝ}
    (hBa : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap a w)) S₀ z‖ ≤ Ba)
    (hBb : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap b w)) S₀ z‖ ≤ Bb) :
    ∃ (U : Transports C a b) (Bp Bf : ℝ), 0 ≤ Bp ∧ 0 ≤ Bf ∧ ∀ᶠ T in atTop,
      (∀ z ∈ S₀, ‖fderivWithin ℝ (incl ∘ stripMap (splice C a b T)) S₀ z‖ ≤ Bp) ∧
      ∃ Fr : CobordismFixedBoundaryAmbientFrame incl (splice C a b T),
        Follows C F a b U T Fr ∧
        (∀ q, cobordismFixedBoundaryFeature incl (splice C a b T) Fr.matrix q ∈
          F.features (γ chordStart)) ∧
        ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap Fr.matrix) S₀ z‖ ≤ Bf := by
  obtain ⟨Ta,Tb,hTa,hTb,Bp,Bm,hBp,_,hRaw⟩ :=
    raw_transports C F a b ha hb he hf hBa hBb
  obtain ⟨Bf,hBf,hm⟩ := matrixField_jet (γ chordStart) F Bm
  refine ⟨⟨Ta,Tb,hTa,hTb⟩,Bp,Bf,hBp,hBf,?_⟩
  filter_upwards [hRaw] with T ht
  obtain ⟨hp,M,hM,hj⟩ := ht
  obtain ⟨hs,hb'⟩ := hm M hM.orthogonal hM.smooth hj
  have ht' := matrix_features (γ chordStart) F (splice C a b T) M
    hM.orthogonal hM.carries
  obtain ⟨Fr,hFr⟩ := ambient_of_features F _ _ _ hs ht'
  refine ⟨hp,Fr,⟨M,hM,hFr⟩,?_,?_⟩
  · rw [hFr]
    exact ht'
  · rw [hFr]
    exact hb'

end JainFirst.Unconditional.CompactCompositionFrames
