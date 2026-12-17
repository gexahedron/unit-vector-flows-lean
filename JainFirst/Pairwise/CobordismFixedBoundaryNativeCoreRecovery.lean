module

public import JainFirst.Pairwise.CobordismFixedBoundaryRecoveredJetNorm
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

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
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

variable [I.Boundaryless]
  [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

/-- Recover a state in the actual smooth core and bound its weighted norm in
terms of the ambient weighted displacement, uniformly before the nearby map
is selected. Thus the original state may be forced into any prescribed
neighborhood of zero by requiring both ambient radius and weighted closeness. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeCoreRecovery
    (F : CobordismFixedBoundaryAmbientFrame i center)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center F.matrix)
    (h₀ : ∀ s, center (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, center (s,chordFinish) ∈ range j₁)
    {δ rate A₀ : ℝ} (hrate : δ < rate) (hA₀ : 0 ≤ A₀)
    (hA : ContDiffOn ℝ ∞ (fun w : Point ↦ F.matrix (q w)) closedStrip)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap center) closedStrip)
    (hχ : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ cobordismFixedBoundaryFeature i center F.matrix (q w))
        closedStrip z‖ ≤ A₀)
    (S : SpatialStripTube I (M := M) δ (cobordismFixedBoundaryTracePlanes j₀ j₁ center F.frame h₀ h₁))
    (hTube : S.compactTube = T.tube) :
    ∃ η > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (u : C(Square, M)),
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip →
      (∀ s : ℝ, u (q (s,0)) ∈ range j₀ ∧ u (q (s,1)) ∈ range j₁) →
      let b : Point → W := fun z ↦ i (u (q z)) - i (center (q z))
      (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
      (∃ C R : ℝ, ∀ z ∈ closedStrip, R ≤ |z.1| →
        ‖b z‖ + ‖fderivWithin ℝ b closedStrip z‖ ≤ C * Real.exp (-(rate * |z.1|))) →
      ∀ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
        ∃ s ∈ S.core, S.map s = u ∧ ‖s‖ ≤ K * ‖hb.toLp (stripJet δ b)‖ := by
  obtain ⟨η, hη, K, hK, H⟩ :=
    T.exists_nativeWeightedRecovery F h₀ h₁ hrate hA₀ hA hu hχ S hTube
  refine ⟨η, hη, 3 * K, by positivity, ?_⟩
  intro u hus hSide b hSmall hDecay hb
  obtain ⟨s, hs, ξ, hmap, hξ, hRaw, hJet⟩ := H u hus hSide hSmall hDecay
  have hc : s ∈ S.core := by
    change s ∈ S.valueTube.region ∩ range
      (representedInclusion δ (cobordismFixedBoundaryTracePlanes j₀ j₁ center F.frame h₀ h₁))
    exact ⟨hs, ⟨⟨(ξ, s), hξ, hRaw⟩, rfl⟩⟩
  exact ⟨s, hc, hmap,
    norm_cobordismFixedBoundary_recoveredWeightedState_le hK.le s ξ b hRaw hb
      (fun z hz ↦ (hJet z hz).2)⟩

end JainFirst.Pairwise
