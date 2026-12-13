module
public import JainFirst.Unconditional.FixedContinuationInverse.Bound
public import JainFirst.Unconditional.FixedContinuationInverse.Transfer
public import JainFirst.Unconditional.FixedContinuationInverse.Estimate
public import JainFirst.Unconditional.FixedContinuationInverse.Alignment

/-! Lift the exact comparison on the phase window from the retained length to the three patches. -/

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

local instance fixAttachmentFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixAttachmentJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixAttachmentJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

def AlignedSlice (p : SliceAt u T side hδ) : Prop :=
  ∀ L (hl : p.neck ≤ L), ∃ e : E ≃ₗᵢ[ℝ] E,
    p.functional ⟨L,hl⟩ =
      p.reference.test.sourceFunctional hδ (breakingShift side L) e.toContinuousLinearEquiv ∧
    ∀ q ∈ componentPhaseWindow p.reference.width,
      ∀ a ∈ ball (0 : E) (T.frames L (p.start_le.trans hl)).tube.radius,
        (T.frames p.neck p.start_le).tube.tube (q-(breakingShift side p.neck,0),e a) =
        (T.frames L (p.start_le.trans hl)).tube.tube (q-(breakingShift side L,0),a)

def selectedLength (T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane
    input output Y) (R : ℝ) : ℝ := max T.start (2*R)

theorem eventually_double (T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane
    input output Y) : ∀ᶠ R in atTop, selectedLength T R = 2*R := by
  filter_upwards [eventually_ge_atTop (T.start/2)] with R hR
  exact max_eq_right (by linarith)

def atDouble (T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane
    input output Y) (R : ℝ) :=
  T.frames (selectedLength T R) (le_max_left _ _)

theorem late_alignment (p : SliceAt u T side hδ) (hp : AlignedSlice p)
    {L H : BraneData I M}
    (Cu : StripLocation incl (CobordismFixedBoundaryFeatures E Amb) δ u.toContinuation
      (fun _ ↦ L) (fun _ ↦ H))
    (ξ : Point → E) :
    ∃ e : ℝ → E ≃ₗᵢ[ℝ] E,
      (∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport p.reference.test.cutoff →
        e R (Cu.insert (atDouble T R) (breakingShift side (2*R)) z (ξ (z+(breakingShift side (2*R),0)))) =
        Cu.referenceVector (T.frames p.neck p.start_le) (breakingShift side p.neck)
          ξ (z+(breakingShift side (2*R),0))) ∧
      (∀ B : ℝ, (∀ᶠ R in atTop,
        HasFixedInverse (p.reference.test.sourceFunctional hδ (breakingShift side (2*R))
          (e R).toContinuousLinearEquiv)
        (stripJetOperator δ (atDouble T R).planes 4 (atDouble T R).stateSymbol) B) →
        ∀ᶠ L in atTop, InverseAt p B L) := by
  choose e he ht using hp
  let c (R : ℝ) := max p.neck (selectedLength T R)
  let f (R : ℝ) := e (c R) (le_max_left _ _)
  have hc : ∀ᶠ R in atTop, p.neck ≤ selectedLength T R := by
    filter_upwards [eventually_ge_atTop (p.neck/2)] with R hR
    exact le_trans (by linarith : p.neck ≤ 2*R) (le_max_right _ _)
  have hf (R : ℝ) (hr : p.neck ≤ selectedLength T R) :
      f R = e (selectedLength T R) hr :=
    congrArg (fun L : Ici p.neck ↦ e L L.property)
      (show (⟨c R,le_max_left _ _⟩ : Ici p.neck) = ⟨selectedLength T R,hr⟩
        from Subtype.ext (max_eq_right hr))
  refine ⟨f,?_,?_⟩
  · filter_upwards [hc,eventually_double T] with R hR hL
    rw [← hL,hf R hR]
    exact Cu.reference_insert (T.frames p.neck p.start_le) (atDouble T R) p.reference ξ
      _ _ (ht _ hR)
  intro B h
  have he' : ∀ᶠ R in atTop, InverseAt p B (2*R) := by
    filter_upwards [h,hc,eventually_double T] with R hi hR hL
    rw [← hL,hf R hR] at hi
    rw [← hL]
    refine ⟨hR,?_⟩
    rw [he _ hR,FramedSectionAt.derivative]
    exact hi
  obtain ⟨N,hN⟩ := eventually_atTop.1 he'
  filter_upwards [eventually_ge_atTop (2*N)] with L hL
  simpa only [show 2*(L/2) = L by ring] using hN (L/2) (by linarith)

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
