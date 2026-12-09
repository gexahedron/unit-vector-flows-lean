module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalDescendant
public import JainFirst.Unconditional.ContinuationLevelClass.UncoveredInternalOldFence
import JainFirst.Unconditional.ContinuationLevelClass.NativeTerminalHalfGapPaidTest
import JainFirst.Unconditional.ContinuationLevelClass.NativePaidTestOldTrimDiagonal

/-! The precise actual-map maximality inequality at a genuinely
uncovered parent puncture. No fictitious child is supplied: the theorem
excludes any genuine new native smaller terminal there. -/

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


theorem FrozenPayloadActualMapPackingCardMaximal.no_uncovered_original_descendant_terminal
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
    (hq : q ∈ P.attachment parent)
    (hNot : ∀ j : Fin N,
      Tendsto (fun n ↦ (P.center j n-P.center parent n)/(P.scale parent n:ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale j n/P.scale parent n) atTop (𝓝 0) → False) : False := by
  have hOldClosed (j : Fin N) : IsClosed (P.domain j) := by
    rcases P.domain_native j with h | h
    · rw [h]; exact isClosed_univ
    · rw [h]; exact isClosed_le continuous_const continuous_im
  obtain ⟨B,hB,hBS,hStrip,hPaid⟩ := C.exists_half_root_gap_paid_native_test g (Q.root parent)
  have hSep (k : ℕ) : ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (C.center n) (C.scale n) B)
      (⋃ j, physicalBubbleFootprint (P.center j n) (P.scale j n)
        (trimmedBubbleDomain (P.domain j) (P.attachment j) k)) :=
    uncovered_parent_puncture_candidate_avoids_fixed_old_tests
      P.center P.scale P.domain P.attachment parent hOldClosed P.scale_nonzero P.pair
      hq hNot hPoint hScale hB.isBounded k
  obtain ⟨τ,hτ,hCharge⟩ := actual_native_paid_test_survives_strict_old_trim_diagonal
    P C.center C.scale B (g.η/2) hStrip hPaid hSep
  let Q' := Q.refineOriginal τ hτ
  let C' := C.refine τ hτ
  have hτT := hτ.tendsto_atTop
  have hη : 0 < g.η/2 := half_pos g.positive
  exact (FrozenPayloadActualMapPackingCardMaximal.no_positive_descendant_residual_on_native_complement
    g Q' (R.refineOriginal τ hτ) hMax (oldActual.refineOriginal hτ) parent C'
    (newFence.refine τ) (newShape.refine hτ) (newMap.refine hτ)
    (hPoint.comp hτT) (hScale.comp hτT) (fun _ ↦ closedStrip) tendsto_id hB hBS)
    ⟨g.η/2,hη,hCharge⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_uncovered_original_descendant_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.no_uncovered_original_descendant_terminal
