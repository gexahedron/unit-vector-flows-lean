module
public import JainFirst.Unconditional.FixedContinuationInverse.Stable
public import JainFirst.Unconditional.MovingEndInverse.NeckPatch
public import JainFirst.Unconditional.MovingEndInverse.Grow

/-! On the cylindrical comparison use the original stationary strip on the inner patch. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance fixMovingStationaryFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixMovingStationaryJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixMovingStationaryJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.FixedContinuationInverse

namespace BreakingNeck

variable {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  {T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y}
  {P₀ : StripData form} {L₀ L₁ : Set M} {x₀ y₀ : HamiltonianChord P₀ L₀ L₁}
  {u : Strip P₀ x₀ y₀} {hδ : 0 ≤ δ} {side : Bool}

set_option quotPrecheck false
local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

open JainFirst.Unconditional.MovingCompositionInverse
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Native.Slice.Block
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse


variable [BoundarylessManifold I M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fixed_moving_stationary [FiniteDimensional ℝ V]
    (T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y)
    (side : Bool) (g : HamiltonianChord P₀ L₀ L₁)
    {D₀ D₁ : ContinuationData form} {i o : C(ChordInterval,M)}
    {A₀ A₁ B₀ B₁ : ChordInterval → Set M}
    (a : ContinuationStrip D₀ A₀ A₁ g.val o)
    (b : ContinuationStrip D₁ B₀ B₁ i g.val)
    (ha : ContinuationStripFullEndJets a δ) (hb : ContinuationStripFullEndJets b δ)
    (C : ChordFlowCoordinates P₀ L₀ L₁ g.val V)
    (hH : ∀ t y, P₀.hamiltonian (t,y) = 0)
    (h : spliced side C a.map b.map (fun R ↦ Y (2*R)))
    (hω : form.IsSymplectic)
    (L H : BraneData I M) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization P₀ L H (fun _ x ↦ x) g gap)
    (hv : vertical T.coefficients)
    (he : fixedEnd D P₀ lower upper lowerBrane upperBrane L H side) :
    ∃ B : EndPatch E (fun R ↦ (atDouble T R).planes) (fun R ↦ (atDouble T R).stateSymbol) side δ 1,
      (stripJetOperator 0 B.X 4 B.A).IsInvertible := by
  have hp : spliced side C a.map b.map (fun R ↦ Y (selectedLength T R)) := by
    filter_upwards [h,eventually_double T] with R hR heq
    rw [heq]
    exact hR
  obtain ⟨N,hs⟩ := small_of_spliced (atDouble T) side a b ha hb C hH hp
  refine stationary_patch (atDouble T) side N hω L H hl hu hl' hu' hδ hg hSpec hv hs ?_ ?_
  · filter_upwards [he.inner side] with R hR z hz
    have h' := (hR z hz).2.2.2.2
    exact ⟨fun y ↦ (h' z.2 y).1,fun y ↦ (h' z.2 y).2.trans (hH z.2 y)⟩
  · filter_upwards [he.inner side] with R hR s hz
    obtain ⟨hl,hu,hl',hu',_⟩ := hR _ hz
    exact ⟨hl,hu,hl',hu'⟩

theorem fixed_negative_spliced
    (C : ChordFlowCoordinates P₀ L₀ L₁ x₀.val V)
    (hH : ∀ t y, P₀.hamiltonian (t,y) = 0)
    (w : ContinuationStrip D lower upper input x₀.val) (u : Strip P₀ x₀ y₀)
    {r : ℝ} (h : NegativeBreakingPreglueAt C w u r) :
    spliced false C u.map w.map (fun R ↦ negativeBreakingPreglue C w u (2*R)) :=
  spliced_of_held false (negative_held_cut C hH w u h)

theorem fixed_positive_spliced
    (C : ChordFlowCoordinates P₀ L₀ L₁ x₀.val V)
    (hH : ∀ t y, P₀.hamiltonian (t,y) = 0)
    (w : ContinuationStrip D lower upper x₀.val output) (u : Strip P₀ y₀ x₀)
    {r : ℝ} (h : PositiveBreakingPreglueAt C w u r) :
    spliced true C w.map u.map (fun R ↦ positiveBreakingPreglue C w u (2*R)) := by
  apply spliced_of_held true
  simpa only [breakingCenter, breakingShift, ite_true,neg_neg] using positive_held_cut C hH w u h


end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
