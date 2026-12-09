module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualMaximal
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmaller
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual

/-! Compact tests in a genuine clean signed boundary lens lose their
original continuation mass. Positive limsup would produce a new
terminal, not merely a charged region possibly already paid for. -/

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
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- A fixed compact native test disjoint from the actual finite intrusive
set has vanishing original energy. It remains in the actual closed
original strip after the signed coordinate and retained level shift. -/
theorem compact_boundary_actual_clean_fixed_lens_mass_tendsto_zero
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
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hcR : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hCentre : P.center inner = fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) +
      LInv (boundarySourceAffine top (p (Q.root inner)) (c n)))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAdjacent : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ HP)
    (hLens : ∀ S : Set ℂ, IsCompact S →
      Disjoint S ((F.map (compactBoundaryPhysicalOffsetEmbedding top) : Finset ℂ) : Set ℂ) →
      ∀ m : ℕ, ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) S)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {T : Set ℂ} (hT : IsCompact T) (hTF : T ⊆ HP \ (F : Set ℂ)) :
    let s := a (level (Q.root inner)) ∘ R.select
    let A := boundarySourceAffine top (p (Q.root inner))
    let W (n : ℕ) := originalNeckProbeFootprint A (s n) (aff (c n) (d n) '' T)
    (∀ᶠ n in atTop, W n ⊆ closedStrip) ∧ Tendsto (fun n ↦
      ∫ z in W n, continuationDensity D (u (P.subsequence n)).map z) atTop (𝓝 0) := by
  dsimp only
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let A := boundarySourceAffine top (p root)
  let W n := originalNeckProbeFootprint A (s n) (aff (c n) (d n) '' T)
  let mass n := ∫ z in aff (c n) (d n) '' T,
    selectedShiftedBubbleDensity u P.subsequence s n (LInv (A z))
  have hMaps : ∀ᶠ n in atTop, MapsTo A (aff (c n) (d n) '' T) closedStrip := by
    filter_upwards [compact_comparable_affine_eventually_maps (ball_mem_nhds 0 one_pos) hc hd hd₀ hT] with n hn
    rintro _ ⟨z,hz,rfl⟩
    have hz' : aff (c n) (d n) z ∈ HP := by
      change 0 ≤ (aff (c n) (d n) z).im
      simpa only [StableExtraction.planeRescale,Complex.add_im,hcR,zero_add,Complex.smul_im,smul_eq_mul]
        using mul_nonneg (hd n).le (hTF hz).1
    exact boundarySourceAffine_mem_strip top hEdge le_rfl ⟨hz',hn hz⟩
  refine ⟨hMaps.mono (fun n hn ↦ originalNeckProbeFootprint_subset (s n) hn),?_⟩
  have hMass : Tendsto mass atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun b hb ↦ Eventually.of_forall fun n ↦ hb.trans_le ?_,?_⟩
    · exact integral_nonneg (fun _ ↦ (selected_shifted_bubble_density_control u P.subsequence s n).2.1 _)
    intro η hη
    by_contra hFail
    have hFreq : ∃ᶠ n in atTop, η ≤ mass n :=
      (not_eventually.1 hFail).mono fun _ hn ↦ le_of_not_gt hn
    obtain ⟨τ,hτ,hCharge⟩ := extraction_of_frequently_atTop hFreq
    let Qτ := Q.refineOriginal τ hτ
    let Rτ := R.refineOriginal τ hτ
    have hτT := hτ.tendsto_atTop
    have hAdjacent' := fun j q hq hPt hSc ↦ intermediate_lens_ancestor_rates_refine_eventual
      inner P.scale_nonzero (P.pair inner) hAdjacent hτ j q hq hPt hSc
    have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
      cases top
      · exact hL
      · exact hU
    obtain ⟨γ,hγ,κ,q,y,r,hκ,_,hq,_,hy,hr,hr₀,hSmall⟩ :=
      compact_boundary_actual_adjacent_comparable_charge_is_smaller
        g Qτ Rτ hMax (oldActual.refineOriginal hτ) inner top hBrane hEdge
        (hτT.eventually hData) (c := c ∘ τ) (d := d ∘ τ) (fun n ↦ hcR (τ n))
        (hc.comp hτT) (fun n ↦ hd (τ n)) (hd₀.comp hτT)
        (by exact congrArg (fun c' ↦ c' ∘ τ) hCentre) (hInner.comp hτT) hAdjacent'
        (hτT.eventually hB) F hF hT hTF hη (Eventually.of_forall hCharge)
    let ρ := τ ∘ κ
    have hρ : StrictMono ρ := hτ.comp hκ
    have hρT := hρ.tendsto_atTop
    let Qρ := Q.refineOriginal ρ hρ
    let Rρ := R.refineOriginal ρ hρ
    exact no_compact_actual_smaller_signed_off_finite_probe
      g Qρ Rρ hMax (oldActual.refineOriginal hρ) inner top hL hU hCut hNeg hPos
      (hρT.eventually hData) (c := c ∘ ρ) (d := d ∘ ρ) (hc.comp hρT)
      (fun n ↦ hd (ρ n)) (hd₀.comp hρT)
      (by exact congrArg (fun c' ↦ c' ∘ ρ) hCentre) hy hr hr₀ F hq.2
      (fun S hS hDis m ↦ hρT.eventually (hLens S hS hDis m)) hγ hSmall (hρT.eventually hB)
  refine hMass.congr' ?_
  filter_upwards [hMaps] with n hn
  exact integral_original_neck_probe u P.subsequence s n
    (measurePreserving_boundarySourceAffine top (p root))
    (measurableEmbedding_boundarySourceAffine top (p root)) hn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_actual_clean_fixed_lens_mass_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_actual_clean_fixed_lens_mass_tendsto_zero
