module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowingSmaller
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalInsertion

/-! A true smaller-scale chart with finite lens position off the
classified old intrusions is a new original terminal chart. A smaller
chart at a prior intrusion is not declared new by this theorem. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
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

/-- A smaller-scale analytic candidate attached away from genuine
intrusive old lens centres cannot survive actual-map maximality.
The original positive residual charge is proved internally. -/
theorem FrozenPayloadActualMapPackingCardMaximal.no_smaller_lens_terminal
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (F : Finset ℂ)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) B)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (newShape : NativePhysicalChartShape C.center C.scale C.domain)
    (newMap : NativePhysicalAffineMapReadback u P.subsequence C.center C.scale C.map C.domain C.exceptional)
    (newAnchor : NativeAffineRootAnchor (a (level root) ∘ R.select) C.center C.scale (p root))
    {offset : ℂ} (hGood : offset ∉ F)
    (hOffset : Tendsto (fun n ↦ (C.center n-P.center inner n)/(d n : ℂ)) atTop (𝓝 offset))
    (hSmall : Tendsto (fun n ↦ C.scale n/d n) atTop (𝓝 0)) : False := by
  have hClosed : IsClosed C.domain := by
    rcases C.domain_native with hu | hp
    · rw [hu]; exact isClosed_univ
    · rw [hp]; exact isClosed_le continuous_const continuous_im
  have hPositive : g.η/2 < ∫ z in C.domain, JainFirst.boundaryAreaDensity form C.map C.domain z :=
    (half_lt_self g.positive).trans_le
      ((g.universal root C.terminal.payload C.terminal.confined).trans_eq C.terminal.area)
  obtain ⟨B,ρ,hB,hBS,hρ,_,hCharge⟩ :=
    native_smaller_annular_compact_charge_in_growing_residual
      P.center P.scale P.domain P.attachment inner hd F hLens hGood hOffset hSmall
      hClosed C.exceptional C.tests C.integrable hPositive
  let Q' := Q.refineOriginal ρ hρ
  let C' := C.refine ρ hρ
  exact (FrozenPayloadActualMapPackingCardMaximal.no_positive_residual_on_native_complement
    g Q' (R.refineOriginal ρ hρ) hMax (oldActual.refineOriginal hρ) root C'
    (newFence.refine ρ) (newShape.refine hρ) (newMap.refine hρ) (newAnchor.refine hρ) (fun _ ↦ closedStrip) tendsto_id hB hBS)
    ⟨g.η/2,half_pos g.positive,hCharge⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_smaller_lens_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_smaller_lens_terminal
