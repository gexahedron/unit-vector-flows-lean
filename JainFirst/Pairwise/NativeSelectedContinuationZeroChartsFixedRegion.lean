module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsNativeRecovery
public import JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-! Every actual continuation strip in the fixed comparison neighborhood
enters the exact original weighted zero chart, at its own Hilbert parameter.
The hypothesis on all member end jets is the earlier selected end-jet theorem. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "q" => (fun z : Point ↦ (stripParameter (Prod.fst z), chordParameter (Prod.snd z)))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]


variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}

variable [I.Boundaryless]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

local notation "Λ" => HilbertParameters
local notation "Lower" => (fun _ : ChordInterval ↦ range j₀)
local notation "Upper" => (fun _ : ChordInterval ↦ range j₁)

/-- No neighborhood is imposed on the Banach-coordinate norm: it is
every nearby actual native solution that gives an exact regional zero.
The state, original family parameter and full chords are unchanged. -/
theorem exists_regionalZero_of_nearby_fixedContinuation
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
    {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (family.data a₀) Lower Upper input output)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
    {δ A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hχ : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ cobordismFixedBoundaryFeature i u.map F.matrix (q w))
        Floer.closedStrip z‖ ≤ A₀)
    (S : SpatialStripTube I (M := M) δ (cobordismFixedBoundaryTracePlanes j₀ j₁
      u.map F.frame u.atLower u.atUpper))
    (hTube : S.compactTube = T.tube)
    (Ψ : StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁
      u.map F.frame u.atLower u.atUpper) 4 × Λ → StripLp (E := E) 4)
    (hCoreZero : ∀ x ∈ S.core, ∀ b : Λ, Ψ (x, b) = 0 ↔
      ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data b) (S.map x) z = 0)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ b (v : ContinuationStrip (family.data b) Lower Upper input output),
      ContinuationStripFullEndJets v δ) :
    ∀ r > (0 : ℝ), ∃ η > (0 : ℝ), ∀ b (v : ContinuationStrip (family.data b) Lower Upper input output),
      (∀ z ∈ Floer.closedStrip, ‖i (stripMap v.map z) - i (stripMap u.map z)‖ ≤ η) →
      ∃ x ∈ S.region, ‖S.fullBoundedValue x‖ < r ∧ S.map x = v.map ∧ Ψ (x, b) = 0 := by
  intro r hr
  obtain ⟨η, hη, _, _, hRecovery⟩ :=
    T.exists_nativeWeightedRecovery_variableRate F u.atLower u.atUpper hA₀
      F.matrix_smooth u.smooth hχ S hTube (min (r/2) (S.radius/2))
      (lt_min (half_pos hr) (half_pos S.radius_pos)) (min_le_right _ _)
  refine ⟨η, hη, fun b v hNear ↦ ?_⟩
  have hSide (s : ℝ) : v.map (q (s,0)) ∈ range j₀ ∧ v.map (q (s,1)) ∈ range j₁ := by
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change v.map (stripParameter s, chordParameter 0) ∈ range j₀ ∧
      v.map (stripParameter s, chordParameter 1) ∈ range j₁
    rw [h₀, h₁]
    exact ⟨v.atLower _, v.atUpper _⟩
  obtain ⟨rate, hRate, C, R, _, _, hDecay⟩ :=
    exists_sameChordContinuation_ambient_firstJetDecay u v hEnd (hAllEnd b v) hIn hOut i i.contMDiff
  obtain ⟨x, hx, ξ, hMap, hξ, hJet, hRead⟩ :=
    hRecovery v.map v.smooth hSide hNear ⟨rate, hRate, C, R, hDecay⟩
  have hVal : ‖S.fullBoundedValue x‖ ≤ min (r/2) (S.radius / 2) := by
    apply (BoundedContinuousFunction.norm_le (le_min (half_pos hr).le (half_pos S.radius_pos).le)).2
    intro w
    rw [S.fullBoundedValue_apply, S.value_smooth ξ x hξ hJet]
    exact (mem_ball_zero_iff.mp (hRead _ (closedStripValuePoint w).property).1).le
  have hV := hVal.trans_lt ((min_le_left _ _).trans_lt (by linarith : r/2 < r))
  have hcore : x ∈ S.core := by
    change x ∈ S.valueTube.region ∩ range (representedInclusion δ _)
    exact ⟨hx, ⟨⟨(ξ, x), hξ, hJet⟩, rfl⟩⟩
  refine ⟨x, hx, hV, hMap, (hCoreZero x hcore b).2 fun z hz ↦ ?_⟩
  rw [hMap]
  exact v.equation z hz

end JainFirst.Pairwise
