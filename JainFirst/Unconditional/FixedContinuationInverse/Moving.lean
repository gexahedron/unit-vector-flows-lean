module
public import JainFirst.Unconditional.FixedContinuationInverse.MovingSlice
public import JainFirst.Unconditional.FixedContinuationInverse.MovingStationary
public import JainFirst.Unconditional.FixedContinuationInverse.Vertical
public import JainFirst.Unconditional.FixedContinuationInverse.Application
public import JainFirst.Unconditional.FixedContinuationInverse.Alignment
public import JainFirst.Unconditional.FixedContinuationInverse.Attachment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract

/-! The two ends of the moving comparison, on the full retained frame family. -/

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

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (Plane × Plane)) × (D → Plane))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb

variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {δ : ℝ} {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}


open Filter JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse

local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable [FiniteDimensional ℝ V]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem NegativeMovingPhase.fixed_inverse
    {input : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper input x.val}
    {u : Strip P x y}
    {T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u}
    (F : NegativeMovingPhase T) (hδ : 0 ≤ δ)
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ)
    (hω : form.IsSymplectic)
    (L H : BraneData IM Target) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hg : δ < gap)
    (hSpec : EndSpectralRealization P L H (fun _ x ↦ x) x gap)
    (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (he : fixedEnd K P lower upper lowerBrane upperBrane L H false)
    (hw : ContinuationStripFullEndJets w δ)
    (huv : ContinuationStripFullEndJets u.toContinuation δ)
    (Cw : StripLocation incl X δ w lowerBrane upperBrane)
    (hj : (stripJetOperator 0 Cw.planes 4
      (stripSmoothWeightSpliceSymbol Cw.coefficient δ)).IsInvertible)
    (ho : RegularOrbit incl δ L H u) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      InverseAt (T := T.toBreakingFrameFamily) (side := false)
        (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) B R := by
  let A := T.toBreakingFrameFamily
  have hv := fixed_actual_vertical W T.coefficients T.frameFeature_eq T.baseReadout
    T.baseReadout_smooth T.readout_eq T.baseReadout_centre
  have hs := fixed_moving_stationary A false x u.toContinuation w huv hw C hH
    (fixed_negative_spliced C hH w u T.preglue_at)
    hω L H hl hu hl' hu' hδ hg hSpec hv he
  exact fixed_at_breaking (T := A) (side := false) (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative)
    (F.aligned_slice hδ hNatural hNative) hω.isNondegenerate L H hs (he.outer false) w Cw hj
    (negative_aligned T.preglue_at (eventually_double A)) ho

theorem PositiveMovingPhase.fixed_inverse
    {output : C(ChordInterval, Target)}
    {w : ContinuationStrip K lower upper x.val output}
    {u : Strip P y x}
    {T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u}
    (F : PositiveMovingPhase T) (hδ : 0 ≤ δ)
    (hNatural : ∀ (f g : Base) (v w : Fibre),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        T.baseReadout (f, v) = T.baseReadout (g, w))
    (hNative : HasOriginalNativeGauges
      (fun R : Ici T.start ↦ (T.frames R R.property).tube) hδ)
    (hω : form.IsSymplectic)
    (L H : BraneData IM Target) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hg : δ < gap)
    (hSpec : EndSpectralRealization P L H (fun _ x ↦ x) x gap)
    (hH : ∀ t y, P.hamiltonian (t,y) = 0)
    (he : fixedEnd K P lower upper lowerBrane upperBrane L H true)
    (hw : ContinuationStripFullEndJets w δ)
    (huv : ContinuationStripFullEndJets u.toContinuation δ)
    (Cw : StripLocation incl X δ w lowerBrane upperBrane)
    (hj : (stripJetOperator 0 Cw.planes 4
      (stripSmoothWeightSpliceSymbol Cw.coefficient δ)).IsInvertible)
    (ho : RegularOrbit incl δ L H u) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      InverseAt (T := T.toBreakingFrameFamily) (side := true)
        (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative) B R := by
  let A := T.toBreakingFrameFamily
  have hv := fixed_actual_vertical W T.coefficients T.frameFeature_eq T.baseReadout
    T.baseReadout_smooth T.readout_eq T.baseReadout_centre
  have hs := fixed_moving_stationary A true x w u.toContinuation hw huv C hH
    (fixed_positive_spliced C hH w u T.preglue_at)
    hω L H hl hu hl' hu' hδ hg hSpec hv he
  exact fixed_at_breaking (T := A) (side := true) (F.toOriginalPhysicalPhaseSlice hδ hNatural hNative)
    (F.aligned_slice hδ hNatural hNative) hω.isNondegenerate L H hs (he.outer true) w Cw hj
    (positive_aligned T.preglue_at (eventually_double A)) ho

end JainFirst.Unconditional.ContinuationPhysicalPhase
