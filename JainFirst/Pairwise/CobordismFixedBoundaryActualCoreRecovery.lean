module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeCoreRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientDifferenceDecay
public import JainFirst.Pairwise.CobordismFixedBoundaryActualTranslation

/-! Exact recovery into the original weighted spatial tube, including its
real boundary planes and its literal two-ended compactified map. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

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
  [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form}
  {input output : HamiltonianChord A (range j₀) (range j₁)}

/-- Nearby literal Floer strips whose actual readouts have the same endpoints
and rate enter the original smooth core, with a bound on the weighted state.
The result is uniform over the interior strip datum and the nearby strip;
the end readout and original frame bounds remain explicit. -/
theorem exists_cobordismFixedBoundary_actualCoreRecovery
    (u : Strip A input output)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
    {δ : ℝ}
    (S : SpatialStripTube I (M := M) δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper))
    (hTube : S.compactTube = T.tube)
    {x : Bool → M} {rate B₀' : ℝ} (hδ : δ < rate) (hRate : 0 ≤ rate) (hB : 0 ≤ B₀')
    (huEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x out) out rate)
    (hMatrix : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ B₀') :
    ∃ η > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ {D : StripData form} {left right : HamiltonianChord D (range j₀) (range j₁)}
        (v : Strip D left right),
        (∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x out) out rate) →
        let b : Point → W := fun z ↦ i (stripMap v.map z) - i (stripMap u.map z)
        (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
        ∃ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
          ∃ s ∈ S.core, S.map s = v.map ∧ ‖s‖ ≤ K * ‖hb.toLp (stripJet δ b)‖ := by
  obtain ⟨B, hB', hχ⟩ := exists_cobordismFixedBoundary_boundedActualFeatures
    i u.map F u.smooth hRate huEnd hB hMatrix
  obtain ⟨η, hη, K, hK, H⟩ := T.exists_nativeCoreRecovery F u.atLower u.atUpper hδ hB'
    F.matrix_smooth u.smooth hχ S hTube
  refine ⟨η, hη, K, hK, ?_⟩
  intro D left right v hvEnd b hSmall
  have hDecay := exists_cobordismFixedBoundary_sameEndAmbientDifference_firstJetDecay i
    i.contMDiff (stripMap u.map) (stripMap v.map) u.smooth v.smooth x huEnd hvEnd
  have hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip) :=
    memLp_cobordismFixedBoundary_sameEndAmbientDifference i i.contMDiff
      (stripMap u.map) (stripMap v.map) u.smooth v.smooth x hδ huEnd hvEnd 4
  have hSide (s : ℝ) : v.map (q (s,0)) ∈ range j₀ ∧ v.map (q (s,1)) ∈ range j₁ := by
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change v.map (stripParameter s, chordParameter 0) ∈ range j₀ ∧
      v.map (stripParameter s, chordParameter 1) ∈ range j₁
    rw [h₀, h₁]
    exact ⟨v.atLower _, v.atUpper _⟩
  obtain ⟨C, R, _, _, hD⟩ := hDecay
  exact ⟨hb, H v.map v.smooth hSide hSmall ⟨C,R,hD⟩ hb⟩

end JainFirst.Pairwise
