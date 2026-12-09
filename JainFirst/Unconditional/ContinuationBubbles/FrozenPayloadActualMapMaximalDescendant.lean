module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalInsertion
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalInsertion

/-! A bona fide finite relative descendant on the same physical root
cannot carry positive residual on a good compact test of a maximum. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}


theorem FrozenPayloadActualMapPackingCardMaximal.no_positive_descendant_residual_on_native_complement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N)
    (C : NativeTrimmedPayloadChart u P.subsequence (D' (Q.root parent)) (p (Q.root parent))
      (lo (Q.root parent)) (hi (Q.root parent)) (K (Q.root parent)))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (newShape : NativePhysicalChartShape C.center C.scale C.domain)
    (newMap : NativePhysicalAffineMapReadback u P.subsequence C.center C.scale C.map C.domain C.exceptional)
    {q : ℂ}
    (hPoint : Tendsto (fun n ↦ (C.center n - P.center parent n) / (P.scale parent n : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ C.scale n / P.scale parent n) atTop (𝓝 0))
    (U : ℕ → Set R2) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ C.domain \ (C.exceptional : Set ℂ)) :
    ¬ ∃ η > 0, ∀ᶠ n in atTop, η ≤ ∫ z in
      physicalBubbleFootprint (C.center n) (C.scale n) B ∩ nativeComplementOfGrowingPackingTests P m U n,
      continuationDensity D (u (P.subsequence n)).map z := by
  exact FrozenPayloadActualMapPackingCardMaximal.no_positive_residual_on_native_complement
    g Q R hMax oldActual (Q.root parent) C newFence newShape newMap
    (oldActual.shapes.anchors.descendant_anchor parent hPoint hScale) U hm hB hBS

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_positive_descendant_residual_on_native_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_positive_descendant_residual_on_native_complement
