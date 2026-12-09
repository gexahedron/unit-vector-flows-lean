module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmaller
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActual
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalComparable
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual

/-! A signed boundary pivot may differ from the old sphere centre at
comparable scale. Its exact finite offset and finite exclusions are
retained by actual packing.

Compact same-edge comparable windows cannot contain a new terminal
disc at a genuinely adjacent intermediate scale. Only the smaller-scale
physical charge alternative remains. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- Relative site in the unchanged physical, positively scaled sphere
coordinates, including the actual boundary projection's finite drift. -/
def compactMixedBoundaryOffsetEmbedding (top : Bool) (pivot : ℂ) : ℂ ↪ ℂ :=
  ⟨fun z ↦ pivot+compactBoundaryPhysicalOffset top z,
    fun _ _ h ↦ compact_boundary_physical_offset_injective top (add_left_cancel h)⟩

theorem compact_mixed_boundary_offset_not_mem (top : Bool) (pivot : ℂ) {q : ℂ} {F : Finset ℂ}
    (hq : q ∉ F) : pivot+compactBoundaryPhysicalOffset top q ∉
      F.map (compactMixedBoundaryOffsetEmbedding top pivot) := by
  intro h
  obtain ⟨z,hz,he⟩ := Finset.mem_map.1 h
  exact hq ((compactMixedBoundaryOffsetEmbedding top pivot).injective he ▸ hz)

theorem compact_boundary_root_mixed_comparable_charge_is_smaller
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀))
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hcR : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {pivot : ℂ}
    (hPivot : let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ (((s n : ℂ)+LInv (boundarySourceAffine top (p (Q.root inner)) (c n))) -
        P.center inner n)/(d n:ℂ)) atTop (𝓝 pivot))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAdjacent : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ HP)
    {T : Set ℂ} (hT : IsCompact T) (hTF : T ⊆ HP \ (F : Set ℂ))
    {δ : ℝ} (hδ : 0 < δ)
    (hCharge : let s := a (level (Q.root inner)) ∘ R.select
      let A := boundarySourceAffine top (p (Q.root inner))
      ∀ᶠ n in atTop, δ ≤ ∫ z in aff (c n) (d n) '' T,
        selectedShiftedBubbleDensity u P.subsequence s n (LInv (A z))) :
    let s := a (level (Q.root inner)) ∘ R.select
    let A := boundarySourceAffine top (p (Q.root inner))
    let S := HP \ (F : Set ℂ)
    ∃ δ' > 0, ∃ (κ : ℕ → ℕ) (q : ℂ) (y : ℕ → ℂ) (r : ℕ → ℝ),
      StrictMono κ ∧ StrictMono (P.subsequence ∘ κ) ∧ q ∈ S ∧ (∀ n, y n ∈ S) ∧
      Tendsto y atTop (𝓝 q) ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let W := originalNeckProbeFootprint A (s (κ n))
          (aff (c (κ n)) (d (κ n)) '' (HP ∩ closedBall (y n) (r n/2)))
        W ⊆ closedStrip ∧ δ' ≤ ∫ z in W, continuationDensity D (u ((P.subsequence ∘ κ) n)).map z := by
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  have hAlt := compact_selected_boundary_comparable_actual_disc_or_smaller_charge
    u P.subsequence s (D' root) top hBrane hEdge hData hcR hc hd hd₀ hB F hF hT hTF hδ hCharge
  rcases hAlt with hS | hC
  · obtain ⟨δ',hδ',κ,q,y,r,hκ,hq,hy,hY,hr,hr₀,hMass⟩ := hS
    exact ⟨δ',hδ',κ,q,y,r,hκ,P.strict.comp hκ,hq,hy,hY,hr,hr₀,hMass⟩
  · obtain ⟨κ,_,_,C,hCen,hScale,_,_,_,_,_,hκ,_,_,_,_,_,_,_,_,_,_,hFence,⟨hShape⟩,hMap,hAnchor⟩ := hC
    let Qr := Q.refineOriginal κ hκ
    let Rr := R.refineOriginal κ hκ
    have hOffset : Tendsto (fun n ↦ (C.center n - P.center inner (κ n))/(d (κ n) : ℂ))
        atTop (𝓝 pivot) := by
      rw [hCen]
      exact hPivot.comp hκ.tendsto_atTop
    have hScale' : Tendsto (fun n ↦ C.scale n / d (κ n)) atTop (𝓝 (if top then -(1 : ℝ) else 1)) := by
      apply tendsto_const_nhds.congr
      intro n
      rw [hScale]
      cases top
      · exact (div_self (hd (κ n)).ne').symm
      · change -(1:ℝ) = (-d (κ n))/d (κ n)
        rw [neg_div,div_self (hd (κ n)).ne']
    have hRat : (if top then -(1:ℝ) else 1) ≠ 0 := by cases top <;> norm_num
    have hAdjacent' := fun j q hq hPt hSc ↦ intermediate_lens_ancestor_rates_refine_eventual
      inner P.scale_nonzero (P.pair inner) hAdjacent hκ j q hq hPt hSc
    exact False.elim (FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal g Qr Rr hMax
      (oldActual.refineOriginal hκ) inner (fun n ↦ hd (κ n)) (hInner.comp hκ.tendsto_atTop)
      hAdjacent' root C hFence hShape hMap hAnchor hRat hOffset hScale')

theorem no_compact_boundary_root_mixed_smaller_signed_probe
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {c y : ℕ → ℂ} {d r : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {pivot : ℂ}
    (hPivot : let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ (((s n : ℂ)+LInv (boundarySourceAffine top (p (Q.root inner)) (c n))) -
        P.center inner n)/(d n:ℂ)) atTop (𝓝 pivot))
    {q : ℂ} (hy : Tendsto y atTop (𝓝 q)) (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (F : Finset ℂ) (hGood : q ∉ F)
    (hLens : ∀ T : Set ℂ, IsCompact T →
      Disjoint T ((F.map (compactMixedBoundaryOffsetEmbedding top pivot) : Finset ℂ) : Set ℂ) →
      ∀ m : ℕ, ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    {η : ℝ} (hη : 0 < η)
    (hCharge : let s := a (level (Q.root inner)) ∘ R.select
      let A := boundarySourceAffine top (p (Q.root inner))
      ∀ᶠ n in atTop,
        let W := originalNeckProbeFootprint A (s n)
          (aff (c n) (d n) '' (HP ∩ closedBall (y n) (r n/2)))
        W ⊆ closedStrip ∧ η ≤ ∫ z in W, continuationDensity D (u (P.subsequence n)).map z)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B) : False := by
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  obtain ⟨ρ,C,hρ,hFence,⟨hShape⟩,hMap,hAnchor,hOffset,hSmall⟩ :=
    compact_smaller_signed_probe_actual_terminal u hL hU P.subsequence P.strict s hCut hNeg hPos
      (D' root) top (p root) hData hc hd hd₀ hy hr hr₀ hη hCharge hB
  let Qρ := Q.refineOriginal ρ hρ
  let Rρ := R.refineOriginal ρ hρ
  have hpivot : Tendsto (fun n ↦ (((s (ρ n) : ℂ)+LInv (boundarySourceAffine top
      (p root) (c (ρ n)))) - P.center inner (ρ n))/(d (ρ n):ℂ)) atTop (𝓝 pivot) :=
    hPivot.comp hρ.tendsto_atTop
  have hOffset' : Tendsto (fun n ↦ (C.center n - P.center inner (ρ n))/(d (ρ n) : ℂ))
      atTop (𝓝 (pivot+compactBoundaryPhysicalOffset top q)) := by
    refine (hpivot.add hOffset).congr fun n ↦ ?_
    rw [← add_div]
    congr 1
    ring
  apply FrozenPayloadActualMapPackingCardMaximal.no_smaller_lens_terminal g Qρ Rρ hMax
    (oldActual.refineOriginal hρ) inner (fun n ↦ hd (ρ n))
    (F.map (compactMixedBoundaryOffsetEmbedding top pivot)) _ root C hFence hShape hMap hAnchor
    (compact_mixed_boundary_offset_not_mem top pivot hGood) hOffset' hSmall
  intro T hT hDis m
  exact hρ.tendsto_atTop.eventually (hLens T hT hDis m)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_comparable_charge_is_smaller' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_comparable_charge_is_smaller

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.no_compact_boundary_root_mixed_smaller_signed_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.no_compact_boundary_root_mixed_smaller_signed_probe
