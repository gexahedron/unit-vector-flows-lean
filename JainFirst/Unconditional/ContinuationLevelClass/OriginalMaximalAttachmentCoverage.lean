module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalInsertion
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalInsertion
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinementHeredity
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual

/-! A genuine smaller original chart at an attachment of an actual maximal
packing forces an already represented descendant at that exact point. Pair
compatibility and the root anchor are derived from the old packing and the
relative signed affine limits. This is a geometric insertion bridge: it does
not assert that every declared attachment is singular, nor does it supply an
analytic extraction from a failure of regularity. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

/-- If no old smaller chart lies at the proposed attachment, the old pair
alternatives force the genuine new child to be compatible with every old
chart. Only the finite signed affine geometry is used here. -/
private theorem append_pair_of_unrepresented_attachment
    {N : ℕ} {c : Fin N → ℕ → ℂ} {r : Fin N → ℕ → ℝ}
    {Z : Fin N → Finset ℂ} {b : ℕ → ℂ} {s : ℕ → ℝ} {W : Finset ℂ}
    (hr : ∀ i n, r i n ≠ 0) (hs : ∀ n, s n ≠ 0)
    (hPairs : ∀ i j, i ≠ j → BubbleChartPair c r Z i j)
    (parent : Fin N) {z : ℂ} (hz : z ∈ Z parent)
    (hPoint : Tendsto (fun n ↦ (b n-c parent n)/(r parent n : ℂ)) atTop (𝓝 z))
    (hScale : Tendsto (fun n ↦ s n/r parent n) atTop (𝓝 0))
    (hNone : ∀ j, j ≠ parent →
      ¬ (Tendsto (fun n ↦ (c j n-c parent n)/(r parent n : ℂ)) atTop (𝓝 z) ∧
        Tendsto (fun n ↦ r j n/r parent n) atTop (𝓝 0))) :
    let c' : Fin (N+1) → ℕ → ℂ := Fin.lastCases b c
    let r' : Fin (N+1) → ℕ → ℝ := Fin.lastCases s r
    let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases W Z
    ∀ i j, i ≠ j → BubbleChartPair c' r' Z' i j := by
  let c' : Fin (N+1) → ℕ → ℂ := Fin.lastCases b c
  let r' : Fin (N+1) → ℕ → ℝ := Fin.lastCases s r
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases W Z
  change ∀ i j, i ≠ j → BubbleChartPair c' r' Z' i j
  have hNZ : ∀ i n, r' i n ≠ 0 := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [r', Fin.lastCases_last] using hs
    | cast i => simpa only [r', Fin.lastCases_castSucc] using hr i
  have hOld (i j : Fin N) (hij : i ≠ j) :
      BubbleChartPair c' r' Z' i.castSucc j.castSucc := by
    rcases hPairs i j hij with hd | ⟨q,hq,hp,ht⟩ | ⟨q,hq,hp,ht⟩
    · exact .distant (by simpa only [c', r', Fin.lastCases_castSucc] using hd)
    · exact .childRight q
        (by simpa only [Z', Fin.lastCases_castSucc] using hq)
        (by simpa only [c', r', Fin.lastCases_castSucc] using hp)
        (by simpa only [r', Fin.lastCases_castSucc] using ht)
    · exact .childLeft q
        (by simpa only [Z', Fin.lastCases_castSucc] using hq)
        (by simpa only [c', r', Fin.lastCases_castSucc] using hp)
        (by simpa only [r', Fin.lastCases_castSucc] using ht)
  have hz' : z ∈ Z' parent.castSucc := by
    simpa only [Z', Fin.lastCases_castSucc] using hz
  have hPoint' : Tendsto
      (fun n ↦ (c' (Fin.last N) n-c' parent.castSucc n)/(r' parent.castSucc n : ℂ))
      atTop (𝓝 z) := by
    simpa only [c', r', Fin.lastCases_last, Fin.lastCases_castSucc] using hPoint
  have hScale' : Tendsto
      (fun n ↦ r' (Fin.last N) n/r' parent.castSucc n) atTop (𝓝 0) := by
    simpa only [r', Fin.lastCases_last, Fin.lastCases_castSucc] using hScale
  have hNew (j : Fin N) : BubbleChartPair c' r' Z' j.castSucc (Fin.last N) := by
    by_cases hj : j = parent
    · subst j
      exact .childRight z hz' hPoint' hScale'
    · rcases finite_child_pair_from_ancestor hNZ (hOld parent j hj.symm)
        hz' hPoint' hScale' with hGood | hRepeat
      · exact hGood
      · exact (hNone j hj ⟨
          by simpa only [c', r', Fin.lastCases_castSucc] using hRepeat.2.1,
          by simpa only [r', Fin.lastCases_castSucc] using hRepeat.2.2⟩).elim
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j =>
      rcases hNew j with hd | ⟨q,hq,hp,ht⟩ | ⟨q,hq,hp,ht⟩
      · exact .distant (hd.congr fun n ↦ by rw [dist_comm, max_comm])
      · exact .childLeft q hq hp ht
      · exact .childRight q hq hp ht
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact hNew i
    | cast j => exact hOld i j (fun h ↦ hij (congrArg Fin.castSucc h))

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

/-- A genuine terminal chart extracted from the same original maps at a
smaller signed scale over an old attachment forces an already represented
descendant at exactly that attachment on the original packing clock.

The new chart carries its actual source fence, shape and map readback.
Its root anchor and every old/new pair relation are conclusions of the
relative geometry, not additional insertion assumptions. A common strict
refinement makes all scales nonzero. The fixed old pair alternatives then
recover the asserted descendant and its exact point before refinement. -/
theorem FrozenPayloadActualMapPackingCardMaximal.exists_old_descendant_at_original_attachment
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N) {z : ℂ} (hz : z ∈ P.attachment parent)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ)
    (C : NativeTrimmedPayloadChart u (P.subsequence ∘ ρ)
      (D' (Q.root parent)) (p (Q.root parent))
      (lo (Q.root parent)) (hi (Q.root parent)) (K (Q.root parent)))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    (newShape : NativePhysicalChartShape C.center C.scale C.domain)
    (newMap : NativePhysicalAffineMapReadback u (P.subsequence ∘ ρ)
      C.center C.scale C.map C.domain C.exceptional)
    (hPoint : Tendsto
      (fun n ↦ (C.center n-P.center parent (ρ n))/(P.scale parent (ρ n) : ℂ))
      atTop (𝓝 z))
    (hScale : Tendsto (fun n ↦ C.scale n/P.scale parent (ρ n)) atTop (𝓝 0)) :
    ∃ child : Fin N, child ≠ parent ∧
      Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
        atTop (𝓝 z) ∧
      Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0) := by
  classical
  by_contra hNone
  have hOldNZ : ∀ᶠ n in atTop, ∀ j : Fin N, P.scale j (ρ n) ≠ 0 :=
    eventually_all.2 fun j ↦ hρ.tendsto_atTop.eventually (P.scale_nonzero j)
  obtain ⟨κ,hκ,hNZ⟩ := extraction_of_eventually_atTop (hOldNZ.and C.scale_nonzero)
  let ν : ℕ → ℕ := ρ ∘ κ
  have hν : StrictMono ν := hρ.comp hκ
  let C' : NativeTrimmedPayloadChart u (P.subsequence ∘ ν)
      (D' (Q.root parent)) (p (Q.root parent))
      (lo (Q.root parent)) (hi (Q.root parent)) (K (Q.root parent)) :=
    C.refine κ hκ
  have hPoint' : Tendsto
      (fun n ↦ (C'.center n-P.center parent (ν n))/(P.scale parent (ν n) : ℂ))
      atTop (𝓝 z) :=
    hPoint.comp hκ.tendsto_atTop
  have hScale' : Tendsto (fun n ↦ C'.scale n/P.scale parent (ν n)) atTop (𝓝 0) :=
    hScale.comp hκ.tendsto_atTop
  have hNone' (j : Fin N) (hj : j ≠ parent) :
      ¬ (Tendsto (fun n ↦ (P.center j (ν n)-P.center parent (ν n)) /
          (P.scale parent (ν n) : ℂ)) atTop (𝓝 z) ∧
        Tendsto (fun n ↦ P.scale j (ν n)/P.scale parent (ν n)) atTop (𝓝 0)) := by
    intro hNew
    obtain ⟨q,_,hOldPoint,hOldScale⟩ :=
      nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair j parent) hν
        ⟨z,hz,hNew.1,hNew.2⟩
    have hq : q = z := tendsto_nhds_unique (hOldPoint.comp hν.tendsto_atTop) hNew.1
    exact hNone ⟨j,hj,by simpa only [hq] using hOldPoint,hOldScale⟩
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases C'.exceptional P.attachment
  have hPair :
      let c : Fin (N+1) → ℕ → ℂ := Fin.lastCases C'.center (fun j ↦ P.center j ∘ ν)
      let r : Fin (N+1) → ℕ → ℝ := Fin.lastCases C'.scale (fun j ↦ P.scale j ∘ ν)
      ∀ i j, i ≠ j → BubbleChartPair c r Z' i j :=
    append_pair_of_unrepresented_attachment
      (fun j n ↦ (hNZ n).1 j) (fun n ↦ (hNZ n).2)
      (fun i j hij ↦ (P.pair i j hij).refine hν) parent hz hPoint' hScale' hNone'
  have hAnchor := oldActual.shapes.anchors.descendant_anchor_refined parent hν hPoint' hScale'
  exact FrozenPayloadActualMapPackingCardMaximal.no_insert_on_original_refinement
    g Q R hMax oldActual ν hν (Q.root parent) C'
    (newFence.refine κ) (newShape.refine hκ) (newMap.refine hκ) hAnchor Z'
    (fun j ↦ by
      rw [show Z' j.castSucc = P.attachment j from Fin.lastCases_castSucc ..])
    (by
      change C'.exceptional ⊆ Z' (Fin.last N)
      rw [show Z' (Fin.last N) = C'.exceptional from Fin.lastCases_last ..])
    hPair

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.exists_old_descendant_at_original_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapPackingCardMaximal.exists_old_descendant_at_original_attachment
