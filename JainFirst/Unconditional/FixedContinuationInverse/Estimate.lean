module
public import JainFirst.Unconditional.FixedContinuationInverse.Member
public import JainFirst.Unconditional.FixedContinuationInverse.Insertion
public import JainFirst.Unconditional.MovingEndInverse.Joint

/-! Assemble the estimate once for a fixed equation at one end. The stationary patch and the end agreements are supplied at that sign. -/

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

local instance fixedEstimateFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixedEstimateJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixedEstimateJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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




open JainFirst.Unconditional.MovingCompositionInverse
open JainFirst.Unconditional.CompactCompositionInverse
open JainFirst.Native.Slice.Block

namespace BreakingNeck

local notation "S₀" => Floer.closedStrip
local notation "Triple" => (E × E × E)

variable [BoundarylessManifold I M] {P₀ : StripData form} {L₀ L₁ : Set M}
  {g : HamiltonianChord P₀ L₀ L₁}
  {A : FixedCoefficients incl F} {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  (U : ∀ R, FramedSectionAt D δ lower upper lowerBrane upperBrane input output A (Y R))
  (side : Bool)

local notation "Ω" T:max => domain side T

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
  JainFirst.Unconditional.FixedContinuationInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

variable {L' H' : BraneData I M}

theorem fixed_estimate (hω : form.IsNondegenerate)
    (L H : BraneData I M) (hδ : 0 ≤ δ)
    (hS : ∃ S : EndPatch E (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol) side δ 1,
      (stripJetOperator 0 S.X 4 S.A).IsInvertible)
    (ha : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex side),
      let y := z+(breakingCenter side R,0)
      AgreesAt D (ContinuationData.ofStripData P₀) y (y+(breakingShift side (2*R),0)) ∧
      lowerBrane (stripParameter y.1) = L ∧ upperBrane (stripParameter y.1) = H)
    (w : ContinuationStrip D lower upper i₀ o₀)
    {x y : HamiltonianChord P₀ L₀ L₁} (u : Strip P₀ x y)
    (Cw : StripLocation incl X δ w lowerBrane upperBrane)
    (Cu : StripLocation incl (CobordismFixedBoundaryFeatures E Amb) δ u.toContinuation
      (fun _ ↦ L) (fun _ ↦ H))
    (J : InteriorPhaseTest E)
    (ξ χ : Point → E) (e : ℝ → E ≃ₗᵢ[ℝ] E)
    (hrec : AlignedRecovery side hδ J ξ χ (stripJetOperator 0 Cu.planes 4
      (stripDirectionalSymbol Cu.coefficient (breakingSlope side δ))))
    (hj : (stripJetOperator 0 Cw.planes 4
      (stripSmoothWeightSpliceSymbol Cw.coefficient δ)).IsInvertible)
    (hp : aligned side w.map u.map Y)
    (htr : ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport J.cutoff →
      e R (Cu.insert (U R) (breakingShift side (2*R)) z (ξ (z+(breakingShift side (2*R),0)))) =
      χ (z+(breakingShift side (2*R),0))) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasFixedInverse (J.sourceFunctional hδ (breakingShift side (2*R)) (e R).toContinuousLinearEquiv)
        (stripJetOperator δ (U R).planes 4 (U R).stateSymbol) B := by
  obtain ⟨S,hS'⟩ := hS
  obtain ⟨B,hv',hplate⟩ := Cu.fixed_orbit_insertion U ξ χ e side hω hδ J hrec htr
    (by
      filter_upwards [hp.2,ha] with R hR heR z hz
      exact ⟨hR z hz,(heR z hz.1).1⟩)
    (by
      filter_upwards [ha] with R heR s hR
      exact (heR (s,0) hR).2.1.symm)
    (by
      filter_upwards [ha] with R heR s hR
      exact (heR (s,1) hR).2.2.symm)
  obtain ⟨D',hw⟩ := Cw.fixed_member_insertion U side hω hj hp.1
  exact fixed_end_patches ξ χ side hδ (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol)
    (fun R ↦ (U R).stateSymbol_ds) e J B S D' hv' hS' hw hplate

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
