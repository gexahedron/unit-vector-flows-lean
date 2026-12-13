module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.CompactPhysicalInverse.Slice
public import JainFirst.Unconditional.CompactPhysicalInverse.Aligned
import all JainFirst.Floer.StripDomain

/-! A uniform sliced estimate in each of the two coupled compact collars. -/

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

local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
  JainFirst.Unconditional.ContinuationCoherentCorrections

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
set_option synthInstance.maxSize 2000

local notation "RegularAt" T:max => ∀ a : Ici (BreakingFrameFamily.start T),
  ∃ G : ContinuousWeightedSourceGaugeFamily
    (fun R : Ici (BreakingFrameFamily.start T) ↦
      (BreakingFrameFamily.frames T R R.property).planes) a,
    ∀ hδ : 0 ≤ δ, HasLocalGaugeNativeC1
      (fun R : Ici (BreakingFrameFamily.start T) ↦ BreakingFrameFamily.frames T R R.property) G hδ

open Filter JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse


open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
local notation "IM" => Iₛ
local notation "Ambient" => Amb
local notation "lower" => (fun _ : ChordInterval ↦ L₀)
local notation "upper" => (fun _ : ChordInterval ↦ L₁)

local instance coupledMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) :=
  ContinuousLinearMap.finiteDimensional

theorem negative_inverse
    {input : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    {T : NegativeCollar lowerBrane upperBrane δ C w u}
    (hδ : 0 ≤ δ) (p : SliceAt u T.toBreakingFrameFamily false hδ)
    (hp : AlignedSlice (side := false) (T := T.toBreakingFrameFamily) p)
    (hω : (sphereProductForm D).IsSymplectic)
    (L H : BraneData IM Target) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hg : δ < gap)
    (hSpec : EndSpectralRealization P L H (chordFlow P 0) x gap)
    (hRate : EndpointRateSupplier P L₀ L₁ 0)
    (hFlow : ∀ t ∈ Icc (0:ℝ) 1, C.flow t = chordFlow P 0 t)
    {r : ℝ} (hK : K.ExactOnStripData P (Iic r))
    (he : fixedEnd K P lower upper lowerBrane upperBrane L H false)
    (Cw : StripLocation incl X δ w lowerBrane upperBrane)
    (hj : (stripJetOperator 0 Cw.planes 4
      (stripSmoothWeightSpliceSymbol Cw.coefficient δ)).IsInvertible)
    (ho : RegularOrbit incl δ L H u) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      InverseAt (T := T.toBreakingFrameFamily) (side := false)
        p B R := by
  let A := T.toBreakingFrameFamily
  have hv : vertical A.coefficients := by
    intro f hf
    obtain ⟨x,hx,e,he⟩ := T.coefficients.featureSet_actual f hf
    rw [T.frameFeature_eq] at hx he
    refine ⟨x,(T.readout_centre f hf).1.trans hx.symm,e,?_⟩
    change ∀ v, chartFibreFDeriv T.coefficients.readout f 0 v = _
    rw [chartFibreFDeriv_eq_comp_inr (T.coefficients.readout_smooth.differentiable (by simp) _),
      (T.readout_centre f hf).2]
    exact he
  have sm := fixed_flow_small A false hω hRate
    (ofStripData_exactOnStripData P (Ici 0)) hK C u.toContinuation w
    hFlow (fixed_negative_flow C w u T.preglue_at)
  have hs := flow_stationary A false _ hω sm hv L H hl hu hl' hu' hδ hg hSpec he
  exact fixed_at_breaking (T := A) (side := false) p
    hp hω.isNondegenerate L H hs (he.outer false) w Cw hj
    (negative_aligned T.preglue_at (eventually_double A)) ho

theorem positive_inverse
    {output : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    {T : PositiveCollar lowerBrane upperBrane δ C w u}
    (hδ : 0 ≤ δ) (p : SliceAt u T.toBreakingFrameFamily true hδ)
    (hp : AlignedSlice (side := true) (T := T.toBreakingFrameFamily) p)
    (hω : (sphereProductForm D).IsSymplectic)
    (L H : BraneData IM Target) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hg : δ < gap)
    (hSpec : EndSpectralRealization P L H (chordFlow P 0) x gap)
    (hRate : EndpointRateSupplier P L₀ L₁ 0)
    (hFlow : ∀ t ∈ Icc (0:ℝ) 1, C.flow t = chordFlow P 0 t)
    {r : ℝ} (hK : K.ExactOnStripData P (Ici r))
    (he : fixedEnd K P lower upper lowerBrane upperBrane L H true)
    (Cw : StripLocation incl X δ w lowerBrane upperBrane)
    (hj : (stripJetOperator 0 Cw.planes 4
      (stripSmoothWeightSpliceSymbol Cw.coefficient δ)).IsInvertible)
    (ho : RegularOrbit incl δ L H u) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      InverseAt (T := T.toBreakingFrameFamily) (side := true)
        p B R := by
  let A := T.toBreakingFrameFamily
  have hv : vertical A.coefficients := by
    intro f hf
    obtain ⟨x,hx,e,he⟩ := T.coefficients.featureSet_actual f hf
    rw [T.frameFeature_eq] at hx he
    refine ⟨x,(T.readout_centre f hf).1.trans hx.symm,e,?_⟩
    change ∀ v, chartFibreFDeriv T.coefficients.readout f 0 v = _
    rw [chartFibreFDeriv_eq_comp_inr (T.coefficients.readout_smooth.differentiable (by simp) _),
      (T.readout_centre f hf).2]
    exact he
  have sm := fixed_flow_small A true hω hRate
    hK (ofStripData_exactOnStripData P (Iic 0)) C w u.toContinuation
    hFlow (fixed_positive_flow C w u T.preglue_at)
  have hs := flow_stationary A true _ hω sm hv L H hl hu hl' hu' hδ hg hSpec he
  exact fixed_at_breaking (T := A) (side := true) p
    hp hω.isNondegenerate L H hs (he.outer true) w Cw hj
    (positive_aligned T.preglue_at (eventually_double A)) ho

end JainFirst.Unconditional.CompactPhysicalInverse
