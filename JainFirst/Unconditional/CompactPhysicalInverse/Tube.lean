module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.CompactPhysicalInverse.Slice
import all JainFirst.Floer.StripDomain

/-! On a moving component window both the physical centre and its entire tube are independent of length after translation. -/

@[expose] public noncomputable section

open JainFirst.Native.StripAnalysis
open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalInverse
open JainFirst.Unconditional.CompactPhysicalCollar
  ContinuationPhysicalPhase FixedContinuationInverse
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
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
variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Amb
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

attribute [local instance] assemblyJetProper

variable {K : Floer.ContinuationData (sphereProductForm (Dart E))}
  {P : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

open StageGluing.Frames.Transport ContinuationEquationContinuity CompactEndPhase
local notation "c₀" => x.val chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m

theorem negative_centre {input : C(ChordInterval,Target)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeCollar lowerBrane upperBrane δ C w u)
    (B R : ℝ) (hR : T.start ≤ R) (hr : 2 * (B + 1) ≤ R)
    (z : Point) (hz : z ∈ componentPhaseWindow B) :
    stripMap (negativeBreakingPreglue C w u R) (z - (breakingShift false R,0)) = stripMap u.map z := by
  obtain ⟨hc,he⟩ := componentPhaseWindow_negative_plateau hr hz
  have ht := (T.preglue_at.at_length R hR).beyond _ hc he
  rw [show z - (breakingShift false R,0) = (z.1 - R,z.2) from
    Prod.ext (rfl) (sub_zero z.2)]
  rw [ht]
  congr 1
  apply Prod.ext
  · simp only [Prod.fst_add]; ring
  · simp only [Prod.snd_add,add_zero]

theorem negative_tube {input : C(ChordInterval,Target)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeCollar lowerBrane upperBrane δ C w u)
    (B R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (hr : 2 * (B + 1) ≤ R) (hs : 2 * (B + 1) ≤ S)
    (z : Point) (hz : z ∈ componentPhaseWindow B)
    (v : Fibre) (hv : v ∈ ball 0 (T.frames R hR).tube.radius) :
    (T.frames S hS).tube.tube (z - (breakingShift false S,0),v) =
      (T.frames R hR).tube.tube (z - (breakingShift false R,0),v) := by
  have hvA : v ∈ ball 0 T.coefficients.radius := by
    simpa only [(T.frames R hR).tube_radius] using hv
  have hq (L : ℝ) : z - (breakingShift false L,0) = (z.1 - L,z.2) :=
    Prod.ext (rfl) (sub_zero z.2)
  have hc (L : ℝ) : z - (breakingShift false L,0) ∈ S₀ := by
    rw [hq]
    exact Ioo_subset_Icc_self hz.2
  obtain ⟨f,_,he⟩ := T.natural
  apply (incl).isSmoothEmbedding.isEmbedding.injective
  rw [← (T.frames S hS).readout_tube _ (hc S) v hvA,
    ← (T.frames R hR).readout_tube _ (hc R) v hvA,he,he,T.features_eq,T.features_eq]
  have h₁ := negative_centre T B R hR hr z hz
  have h₂ := negative_centre T B S hS hs z hz
  have m₁ := left_matrix C T.flow u.map w.map T.transports (T.frame R hR)
    (T.follows R hR) z.1 z.2 (componentPhaseWindow_negative_plateau hr hz).2
  have m₂ := left_matrix C T.flow u.map w.map T.transports (T.frame S hS)
    (T.follows S hS) z.1 z.2 (componentPhaseWindow_negative_plateau hs hz).2
  rw [hq] at h₁ h₂
  rw [hq,hq]
  change f (((chordParameter z.2 : ℝ),incl (stripMap (negativeBreakingPreglue C w u S)
    (z.1 - S,z.2)),stripMap (T.frame S hS).matrix (z.1 - S,z.2)),v) =
    f (((chordParameter z.2 : ℝ),incl (stripMap (negativeBreakingPreglue C w u R)
    (z.1 - R,z.2)),stripMap (T.frame R hR).matrix (z.1 - R,z.2)),v)
  rw [h₁,h₂,m₁,m₂]

theorem positive_centre {output : C(ChordInterval,Target)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveCollar lowerBrane upperBrane δ C w u)
    (B R : ℝ) (hR : T.start ≤ R) (hr : 2 * (B + 1) ≤ R)
    (z : Point) (hz : z ∈ componentPhaseWindow B) :
    stripMap (positiveBreakingPreglue C w u R) (z - (breakingShift true R,0)) = stripMap u.map z := by
  obtain ⟨hc,he⟩ := componentPhaseWindow_positive_plateau hr hz
  have ht := (T.preglue_at.at_length R hR).beyond _ hc he
  rw [show z - (breakingShift true R,0) = (z.1 + R,z.2) from
    Prod.ext (sub_neg_eq_add _ _) (sub_zero z.2)]
  rw [ht]
  congr 1
  apply Prod.ext
  · simp only [Prod.fst_sub]; ring
  · simp only [Prod.snd_sub,sub_zero]

theorem positive_tube {output : C(ChordInterval,Target)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveCollar lowerBrane upperBrane δ C w u)
    (B R S : ℝ) (hR : T.start ≤ R) (hS : T.start ≤ S)
    (hr : 2 * (B + 1) ≤ R) (hs : 2 * (B + 1) ≤ S)
    (z : Point) (hz : z ∈ componentPhaseWindow B)
    (v : Fibre) (hv : v ∈ ball 0 (T.frames R hR).tube.radius) :
    (T.frames S hS).tube.tube (z - (breakingShift true S,0),v) =
      (T.frames R hR).tube.tube (z - (breakingShift true R,0),v) := by
  have hvA : v ∈ ball 0 T.coefficients.radius := by
    simpa only [(T.frames R hR).tube_radius] using hv
  have hq (L : ℝ) : z - (breakingShift true L,0) = (z.1 + L,z.2) :=
    Prod.ext (sub_neg_eq_add _ _) (sub_zero z.2)
  have hc (L : ℝ) : z - (breakingShift true L,0) ∈ S₀ := by
    rw [hq]
    exact Ioo_subset_Icc_self hz.2
  obtain ⟨f,_,he⟩ := T.natural
  apply (incl).isSmoothEmbedding.isEmbedding.injective
  rw [← (T.frames S hS).readout_tube _ (hc S) v hvA,
    ← (T.frames R hR).readout_tube _ (hc R) v hvA,he,he,T.features_eq,T.features_eq]
  have h₁ := positive_centre T B R hR hr z hz
  have h₂ := positive_centre T B S hS hs z hz
  have m₁ := right_matrix C T.flow w.map u.map T.transports (T.frame R hR)
    (T.follows R hR) z.1 z.2 (componentPhaseWindow_positive_plateau hr hz).2
  have m₂ := right_matrix C T.flow w.map u.map T.transports (T.frame S hS)
    (T.follows S hS) z.1 z.2 (componentPhaseWindow_positive_plateau hs hz).2
  rw [hq] at h₁ h₂
  rw [hq,hq]
  change f (((chordParameter z.2 : ℝ),incl (stripMap (positiveBreakingPreglue C w u S)
    (z.1 + S,z.2)),stripMap (T.frame S hS).matrix (z.1 + S,z.2)),v) =
    f (((chordParameter z.2 : ℝ),incl (stripMap (positiveBreakingPreglue C w u R)
    (z.1 + R,z.2)),stripMap (T.frame R hR).matrix (z.1 + R,z.2)),v)
  rw [h₁,h₂,m₁,m₂]


end JainFirst.Unconditional.CompactPhysicalInverse
