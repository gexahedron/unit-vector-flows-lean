module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.OfSets
import all JainFirst.Floer.StripDomain

/-! Apply the collar to the supplied pair of named branes on the same supports. -/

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

open ContinuationEquationContinuity JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "M" => Target
local notation "IM" => Iₛ

theorem negative_branes
    (low high : BraneData IM M)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hσ).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hσ).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {L₀ L₁ : Set M} (hl : low.support = L₀) (hh : high.support = L₁)
    {D₀ : Floer.ContinuationData σ} {Pm Pp : StripData σ} {O K' : Set M}
    (family : AdmissibleContinuationFamily D₀ Pm Pp O K') (b : Λ) {P : StripData σ}
    (hcol : NegativeExactCollar (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval,M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input x.val)
    (u : Strip P x y) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : NegativeCollar (fun _ ↦ low) (fun _ ↦ high) δ C w u,
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hr₀ : range ⇑j₀ = L₀ := by
    rw [← hl]
    simp only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have hr₁ : range ⇑j₁ = L₁ := by
    rw [← hh]
    simp only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have h := negative_ofSets j₀ j₁ hr₀ hr₁ family b hcol C w u endD hBw hδ
  rwa [hj₀,hj₁] at h

theorem positive_branes
    (low high : BraneData IM M)
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (hσ).isNondegenerate.IsLagrangianEmbedding low.model low.embedding)
    (hHigh : (hσ).isNondegenerate.IsLagrangianEmbedding high.model high.embedding)
    {L₀ L₁ : Set M} (hl : low.support = L₀) (hh : high.support = L₁)
    {D₀ : Floer.ContinuationData σ} {Pm Pp : StripData σ} {O K' : Set M}
    (family : AdmissibleContinuationFamily D₀ Pm Pp O K') (b : Λ) {P : StripData σ}
    (hcol : PositiveExactCollar (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval,M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val output)
    (u : Strip P y x) (endD : NondegenerateEnd P L₀ L₁)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : PositiveCollar (fun _ ↦ low) (fun _ ↦ high) δ C w u,
      ∀ a : Ici T.start, ∃ G : ContinuousWeightedSourceGaugeFamily
        (fun R : Ici T.start ↦ (T.frames R R.property).planes) a,
        HasLocalGaugeNativeC1 (fun R : Ici T.start ↦ T.frames R R.property) G hδ := by
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  have hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = low := by
    cases low
    simp only [j₀,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = high := by
    cases high
    simp only [j₁,cobordismFixedBoundary_embeddingBrane,SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hr₀ : range ⇑j₀ = L₀ := by
    rw [← hl]
    simp only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have hr₁ : range ⇑j₁ = L₁ := by
    rw [← hh]
    simp only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support]
  have h := positive_ofSets j₀ j₁ hr₀ hr₁ family b hcol C w u endD hBw hδ
  rwa [hj₀,hj₁] at h


end JainFirst.Unconditional.CompactPhysicalCollar
