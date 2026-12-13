module
public import JainFirst.Unconditional.FixedContinuationInverse.CompactSlice
public import JainFirst.Unconditional.FixedContinuationInverse.FlowStationary
public import JainFirst.Unconditional.FixedContinuationInverse.FlowSmall
public import JainFirst.Unconditional.FixedContinuationInverse.Application
public import JainFirst.Unconditional.FixedContinuationInverse.Alignment
public import JainFirst.Unconditional.FixedContinuationInverse.Attachment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract

/-! The two ends on a compact target retain the Hamiltonian along the full shared chord. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

attribute [local instance] assemblyJetProper
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck


variable {D : Type} [Fintype D]
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

open Filter JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse

local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable [FiniteDimensional ℝ V]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

local notation "IM" => sphereProductModel D
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "lower" => (fun _ : ChordInterval ↦ L₀)
local notation "upper" => (fun _ : ChordInterval ↦ L₁)

local instance compactFixedMatrixFinite : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) :=
  ContinuousLinearMap.finiteDimensional

theorem NegativeCompactPhase.fixed_inverse
    {input : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    {T : NegativeCompactFrames lowerBrane upperBrane δ C w u}
    (F : NegativeCompactPhase T) (hδ : 0 ≤ δ)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ)
    (hω : form.IsSymplectic)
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
        (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) B R := by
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
  exact fixed_at_breaking (T := A) (side := false) (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative)
    (F.aligned_slice hδ hNatural hNative) hω.isNondegenerate L H hs (he.outer false) w Cw hj
    (negative_aligned T.preglue_at (eventually_double A)) ho

theorem PositiveCompactPhase.fixed_inverse
    {output : C(ChordInterval, D → UnitSphere)}
    {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    {T : PositiveCompactFrames lowerBrane upperBrane δ C w u}
    (F : PositiveCompactPhase T) (hδ : 0 ≤ δ)
    (hNatural : ClockIndependentDisplacementReadout T.coefficients.readout)
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ)
    (hω : form.IsSymplectic)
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
        (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) B R := by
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
  exact fixed_at_breaking (T := A) (side := true) (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative)
    (F.aligned_slice hδ hNatural hNative) hω.isNondegenerate L H hs (he.outer true) w Cw hj
    (positive_aligned T.preglue_at (eventually_double A)) ho

end JainFirst.Unconditional.ContinuationPhysicalPhase
