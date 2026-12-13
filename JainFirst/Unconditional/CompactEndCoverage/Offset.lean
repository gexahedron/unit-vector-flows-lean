module
public import JainFirst.Unconditional.MovingEndCoverage.Decay
public import JainFirst.Unconditional.CompactEndCoverage.Fields
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndPhase.Paper
public import JainFirst.Unconditional.MovingEndCoverage.Core
public import JainFirst.Unconditional.MovingEndCoverage.Newton
public import JainFirst.Unconditional.CompactEndFrames.Equation

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Both signs give vanishing offsets in the actual section norm with the given weight and frames. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactCoverOffsetFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactCoverOffsetDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactCoverOffsetDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactCoverOffsetJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactEndFrames
  JainFirst.Unconditional.CompactEndPhase
  JainFirst.Unconditional.MovingEndCoverage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "cut" => (|e.length|+2)
local notation "jetP" => (Jet × (Fibre × ℝ))
local notation "Tgt" => StripLp (E := Fibre) 4
variable (L : ℝ) (hL : W.start ≤ L)
set_option quotPrecheck false
local notation "eqn" => (W.equation L hL)
local notation "State" => StripW1p δ (W.equation L hL).planes 4


open JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationBreakingSlicedInverse

theorem offset_decay (hδ : 0 ≤ δ) (hw : BaseWeight R δ) :
    ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ h : W.start ≤ l, ‖W.joint l h 0‖ < ε := by
  obtain ⟨hv,hu⟩ := jets hw
  cases e with
  | neg t ht i x y w u =>
    let C := CompactCompositionError.coordinates m x
    obtain ⟨N,_,hN⟩ := exists_negativeBreakingPreglueAt_of_tail C w u (|t|+2) (by positivity) (tails R t).1
    let l₀ := max W.start N
    have hl : W.start ≤ l₀ := le_max_left _ _
    let T : NegativeBreakingFrames J Feature
        (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high) δ C w u :=
      { start := l₀
        coefficients := W.coefficients
        frames := fun l h ↦ W.equation l (hl.trans h)
        preglue_at := hN.mono (show N ≤ l₀ from le_max_right _ _) }
    obtain ⟨κ,hκ,b,_,hb⟩ := negative_jet_residual T hδ (hv w) (hu u)
    have hdecay : Tendsto (fun r : ℝ ↦ b * Real.exp (-(κ * r))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul b
    intro ε hε
    filter_upwards [eventually_ge_atTop l₀,hb,hdecay.eventually (gt_mem_nhds hε)] with l h₀ hr hd h
    have hh := hr h₀
    change ‖W.joint l h (0,0)‖ < ε
    rw [W.at_zero_increment l h 0 (W.equation l h).tube.zero_mem_core]
    exact lt_of_le_of_lt hh hd
  | pos t ht i x y w u =>
    let C := CompactCompositionError.coordinates m x
    obtain ⟨N,_,hN⟩ := exists_positiveBreakingPreglueAt_of_tail C w u (|t|+2) (by positivity) (tails R t).2
    let l₀ := max W.start N
    have hl : W.start ≤ l₀ := le_max_left _ _
    let T : PositiveBreakingFrames J Feature
        (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high) δ C w u :=
      { start := l₀
        coefficients := W.coefficients
        frames := fun l h ↦ W.equation l (hl.trans h)
        preglue_at := hN.mono (show N ≤ l₀ from le_max_right _ _) }
    obtain ⟨κ,hκ,b,_,hb⟩ := positive_jet_residual T hδ (hv w) (hu u)
    have hdecay : Tendsto (fun r : ℝ ↦ b * Real.exp (-(κ * r))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul b
    intro ε hε
    filter_upwards [eventually_ge_atTop l₀,hb,hdecay.eventually (gt_mem_nhds hε)] with l h₀ hr hd h
    have hh := hr h₀
    change ‖W.joint l h (0,0)‖ < ε
    rw [W.at_zero_increment l h 0 (W.equation l h).tube.zero_mem_core]
    exact lt_of_le_of_lt hh hd

end JainFirst.Unconditional.CompactEndCoverage
