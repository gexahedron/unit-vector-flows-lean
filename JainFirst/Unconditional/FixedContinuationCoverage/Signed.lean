module

public import JainFirst.Unconditional.FixedContinuationCoverage.Visit
public import JainFirst.Unconditional.ContinuationPreglueCloseness.Paper

/-! Coverage at the original full paths for a single prescribed pair and its prescribed autonomous representative. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.FixedContinuationCoverage

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingValueUniqueness
  JainFirst.Unconditional.ContinuationBreakingZeroReadback
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationPhysicalPhase

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(ChordInterval × ChordInterval, M)}
  {T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue}
  {P : StripData form} {L₀ L₁ : Set M} {x y : HamiltonianChord P L₀ L₁}
  {u : Strip P x y} {hδ : 0 ≤ δ} {shift : ℝ → ℝ}

local notation "sliceAt" u:max T:max shift:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) shift hδ

open JainFirst.Unconditional.ContinuationLimitUniqueness
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueCloseness

def Covers (S : SuppliedCorrections T) (side : Bool)
    (wmap umap : C(Square,M)) (energy : ℝ) : Prop :=
  ∀ (v : ℕ → ContinuationStrip K lower upper input output) (a : ℕ → ℝ),
    Tendsto a atTop (if side then atTop else atBot) →
    SmoothReading (I := I) (fun n ↦ (v n).map) (fun _ ↦ 0) wmap →
    SmoothReading (I := I) (fun n ↦ (v n).map) a umap →
    Tendsto (fun n ↦ (v n).energy) atTop (𝓝 energy) →
    VisitsTail S v

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  {ends : Bool → StripData form} {lo hi : Bool → Set M}
  {i : HamiltonianChord (ends true) (lo true) (hi true)}
  {o : HamiltonianChord (ends false) (lo false) (hi false)}

theorem negative_coverage
    (h : NativeBreakingPreglueCloseness K lower upper ends lo hi)
    {z : HamiltonianChord (ends false) (lo false) (hi false)}
    {C : ChordFlowCoordinates (ends false) (lo false) (hi false) z.val V}
    {w : ContinuationStrip K lower upper i.val z.val}
    {q : Strip (ends false) z o}
    (A : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w q)
    (p : sliceAt q A.toBreakingFrameFamily id hδ)
    (S : SuppliedCorrections A.toBreakingFrameFamily)
    (hs : SameSlice p S) (hc : NearbyCoordinates A.toBreakingFrameFamily) :
    Covers S false w.map q.map (w.energy + q.energy) := by
  intro v a ha hw hq hE
  refine visits_tail false p S hs hc v a ha hq.values ?_
  intro R hR he
  exact h.1 i o v z w q C a R ha hR he hw hq hE
    (eventually_atTop.2 ⟨A.start,A.preglue_at.at_length⟩)

theorem positive_coverage
    (h : NativeBreakingPreglueCloseness K lower upper ends lo hi)
    {z : HamiltonianChord (ends true) (lo true) (hi true)}
    {C : ChordFlowCoordinates (ends true) (lo true) (hi true) z.val V}
    {w : ContinuationStrip K lower upper z.val o.val}
    {q : Strip (ends true) i z}
    (A : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w q)
    (p : sliceAt q A.toBreakingFrameFamily (fun R : ℝ ↦ -R) hδ)
    (S : SuppliedCorrections A.toBreakingFrameFamily)
    (hs : SameSlice p S) (hc : NearbyCoordinates A.toBreakingFrameFamily) :
    Covers S true w.map q.map (w.energy + q.energy) := by
  intro v a ha hw hq hE
  refine visits_tail true p S hs hc v a ha hq.values ?_
  intro R hR he
  exact h.2 i o v z w q C a R ha hR he hw hq hE
    (eventually_atTop.2 ⟨A.start,A.preglue_at.at_length⟩)

end JainFirst.Unconditional.FixedContinuationCoverage
