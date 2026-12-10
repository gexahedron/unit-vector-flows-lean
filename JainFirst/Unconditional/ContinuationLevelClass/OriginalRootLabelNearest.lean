module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalOrder
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection

/-! Nearest roots retain their exact original level and attachment label.
Centres from different retained labels cannot approach each other. A nearest
choice within the same label therefore compares with every original root
on the same source clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}
  {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q} {level : ι → Fin L} {a : Fin L → ℕ → ℝ}

/-- Vanishing actual centre difference forces the exact retained root
label to agree. No relative-scale or affine-parent premise is needed. -/
theorem FrozenPayloadPackingNativeAnchors.root_eq_of_center_difference_zero
    (h : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j,i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    {i j : Fin N}
    (hDiff : Tendsto (fun n ↦ P.center j n-P.center i n) atTop (𝓝 (0:ℂ))) :
    Q.root i = Q.root j := by
  have hc : Tendsto (fun n ↦ (P.center j n).re-(P.center i n).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.sub_re,Complex.zero_re] using
      (Complex.continuous_re.tendsto (0:ℂ)).comp hDiff
  have hLevel : level (Q.root i) = level (Q.root j) := by
    by_contra hNe
    obtain hlt | hlt := lt_or_gt_of_ne hNe
    · exact (not_tendsto_nhds_of_tendsto_atTop (h.original_physical_centres_ordered hOrder hlt) 0) hc
    · exact (not_tendsto_nhds_of_tendsto_atTop (h.original_physical_centres_ordered hOrder hlt) 0)
        (by simpa only [neg_sub,neg_zero] using hc.neg)
  have ht : Tendsto (fun n ↦ P.center j n-(a (level (Q.root j)) (R.select n):ℂ))
      atTop (𝓝 (LInv (p (Q.root i)))) := by
    rw [← hLevel]
    have hSum := hDiff.add (h.anchor i).1
    rw [zero_add] at hSum
    exact hSum.congr fun n ↦ by dsimp only [Function.comp_apply]; abel
  exact hUnique (Prod.ext hLevel
    (Complex.equivRealProdCLM.symm.injective (tendsto_nhds_unique ht (h.anchor j).1)))

/-- Comparisons against roots with the same original root label already
give eventual comparisons against every original root. The proof uses
ordered-level separation, not an assertion that the other roots vanished. -/
theorem FrozenPayloadPackingNativeAnchors.nearest_at_same_root_is_nearest_all
    (h : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j,i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    {β : Type} {roots : β → NativeBubbleRootDatum form}
    (Forest : MatchedNativeBubbleForest P roots)
    (inner : Fin N) (σ : ℕ → ℕ) (hσ : StrictMono σ) (probe : ℕ → ℂ)
    (hAt : Tendsto (fun n ↦ probe n-(a (level (Q.root inner)) (R.select (σ n)):ℂ))
      atTop (𝓝 (LInv (p (Q.root inner)))))
    (hClosest : ∀ j,Forest.parent j = none → Q.root j = Q.root inner → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (σ n)) ≤ dist (probe n) (P.center j (σ n))) :
    ∀ j,Forest.parent j = none → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (σ n)) ≤ dist (probe n) (P.center j (σ n)) := by
  have hDifference : Tendsto (fun n ↦ probe n-P.center inner (σ n)) atTop (𝓝 (0:ℂ)) := by
    have hD := hAt.sub ((h.anchor inner).1.comp hσ.tendsto_atTop)
    rw [sub_self] at hD
    exact hD.congr fun n ↦ by dsimp only [Function.comp_apply]; abel
  have hNear : Tendsto (fun n ↦ dist (probe n) (P.center inner (σ n))) atTop (𝓝 0) := by
    simpa only [norm_zero,dist_eq_norm] using hDifference.norm
  intro j hj
  by_cases hSame : Q.root j = Q.root inner
  · exact hClosest j hj hSame
  · by_contra hBad
    have hOften : ∃ᶠ n in atTop,
        dist (probe n) (P.center j (σ n)) < dist (probe n) (P.center inner (σ n)) := by
      simpa only [not_le] using not_eventually.mp hBad
    obtain ⟨κ,hκ,hBetter⟩ := extraction_of_frequently_atTop hOften
    have hDouble : Tendsto (fun n ↦ 2*dist (probe (κ n)) (P.center inner (σ (κ n))))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using (hNear.comp hκ.tendsto_atTop).const_mul 2
    have hCenters : Tendsto
        (fun n ↦ P.center j (σ (κ n))-P.center inner (σ (κ n))) atTop (𝓝 (0:ℂ)) := by
      apply (tendsto_zero_iff_norm_tendsto_zero).2
      refine squeeze_zero (fun n ↦ norm_nonneg _) ?_ hDouble
      intro n
      rw [← dist_eq_norm]
      calc
        dist (P.center j (σ (κ n))) (P.center inner (σ (κ n))) ≤
            dist (P.center j (σ (κ n))) (probe (κ n))+
              dist (probe (κ n)) (P.center inner (σ (κ n))) := dist_triangle _ _ _
        _ ≤ 2*dist (probe (κ n)) (P.center inner (σ (κ n))) := by
          rw [dist_comm (P.center j (σ (κ n)))]
          linarith [hBetter n]
    exact hSame ((h.refineOriginal (hσ.comp hκ)).root_eq_of_center_difference_zero
      hOrder hUnique hCenters).symm

/-- Choose within the exact original level/attachment family, retain its
literal root tag, and obtain comparison against all original roots on the
same refined source clock. The family is supplied by a represented root. -/
theorem FrozenPayloadPackingNativeAnchors.exists_strict_nearest_root_at_label
    (h : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j,i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    {β : Type} {roots : β → NativeBubbleRootDatum form}
    (Forest : MatchedNativeBubbleForest P roots)
    (root : ι) (hNonempty : ∃ j,Forest.parent j = none ∧ Q.root j = root)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (probe : ℕ → ℂ)
    (hAt : Tendsto (fun n ↦ probe n-(a (level root) (R.select (σ n)):ℂ))
      atTop (𝓝 (LInv (p root)))) :
    ∃ inner,Forest.parent inner = none ∧ Q.root inner = root ∧
      ∃ τ : ℕ → ℕ,StrictMono τ ∧
        ∀ j,Forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe (τ n)) (P.center inner (σ (τ n))) ≤
            dist (probe (τ n)) (P.center j (σ (τ n))) := by
  classical
  let family : Set (Fin N) := {j | Forest.parent j = none ∧ Q.root j = root}
  obtain ⟨inner,hInner,τ,hτ,hClosest⟩ := exists_strict_nearest_finite_probe
    family family.toFinite hNonempty (fun j ↦ P.center j ∘ σ) probe
  refine ⟨inner,hInner.1,hInner.2,τ,hτ,?_⟩
  apply h.nearest_at_same_root_is_nearest_all hOrder hUnique Forest inner (σ ∘ τ)
    (hσ.comp hτ) (probe ∘ τ)
  · simpa only [hInner.2,Function.comp_apply] using hAt.comp hτ.tendsto_atTop
  · intro j hj hSame
    exact Eventually.of_forall (hClosest j ⟨hj,hSame.trans hInner.2⟩)


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.root_eq_of_center_difference_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.root_eq_of_center_difference_zero

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.nearest_at_same_root_is_nearest_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.nearest_at_same_root_is_nearest_all

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.exists_strict_nearest_root_at_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.exists_strict_nearest_root_at_label
