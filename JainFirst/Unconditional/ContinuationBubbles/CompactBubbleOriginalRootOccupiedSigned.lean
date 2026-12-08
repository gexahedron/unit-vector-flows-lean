module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootDisc
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedData
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactCleanChain

/-! The original fixed-brane compact disc root attaches to its actual
filled level, including across finitely many occupied old scales.
The cut and both native rays are original; the actual maximum
supplies clean local tests on every band and no paid-residual premise. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ δP : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

structure CompactOriginalSignedRootOccupiedOutcome
    (P : PhysicalAffinePacking u δP N) (upper : Bool) (q : R2)
    (s : ℕ → ℝ) (c : ℕ → ℂ) (x y : X) where
  select : ℕ → ℕ
  strict : StrictMono select
  original_strict : StrictMono (P.subsequence ∘ select)
  m : ℕ
  width : Fin (m+1) → ℕ → ℝ
  F : SignedBoundaryNeckMiddleIndex m → Finset ℂ
  physical : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine upper q)
    (selectedBubbleWindowMap u (P.subsequence ∘ select) (s ∘ select)) (c ∘ select) width
    univ (if upper then L₁ else L₀) x y F
  mark_eq : y = x

theorem compact_original_signed_disc_root_occupied_attachment
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) (top : Bool) (hEdge : (oldActual.shapes.shape inner).edge = some top)
    (hDom : P.domain inner = HP)
    (hRoot : ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {δ : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) δ univ Z v)
    (hpZ : p (Q.root inner) ∈ Z)
    (hFilled : NativePunctureRemovalOutcome (D' (Q.root inner)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    let root := Q.root inner
    let s := a (level root) ∘ R.select
    let c (n : ℕ) := compactSignedNeckCenter top (p root) (P.center inner n-(s n:ℂ))
    Nonempty (CompactOriginalSignedRootOccupiedOutcome P top (p root) s c
      (w (p root)) (Q.terminal inner).payload.attachmentValue) := by
  dsimp only
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := compactSignedNeckCenter top p₀ (P.center inner n-(s n:ℂ))
  obtain ⟨τ,ρ,hτ,hρ,hρ₀,hWidth,hOut,⟨child,hChild,hIn⟩,_⟩ :=
    compact_original_boundary_disc_root_match_of_empty_gap g Q R hMax oldActual hL hU hCut hNeg hPos
      inner top hEdge hDom hRoot hData hWin hpZ hFilled hB
  let Pτ := P.refineOriginal τ hτ
  let Qτ := Q.refineOriginal τ hτ
  let Rτ := R.refineOriginal τ hτ
  have hRoot' : ¬∃ j,NativeAffineParent Pτ.center Pτ.scale Pτ.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hWidth' : RadialBelow (actualPackedBoundaryWidth (Pτ.scale inner)) ρ := hWidth
  obtain ⟨C⟩ := exists_compact_original_signed_root_clean_bands g Qτ Rτ hMax
    (oldActual.refineOriginal hτ) inner top hEdge hRoot' hL hU hCut hNeg hPos
    (hτ.tendsto_atTop.eventually hData) hρ hρ₀ hWidth' (hτ.tendsto_atTop.eventually hB)
  let ξ := τ ∘ C.select
  have hξ : StrictMono ξ := hτ.comp C.strict
  have hξT := hξ.tendsto_atTop
  have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
    cases top
    · exact hL
    · exact hU
  obtain ⟨hp,hc,hReal,_,_,_,_⟩ := (oldActual.shapes.shape inner).signed_neck_anchor hEdge
    (oldActual.shapes.anchors.anchor inner)
  have hw : w p₀ ∈ (if top then L₁ else L₀) := by
    cases top
    · have he : (p₀.1,(0 : ℝ)) = p₀ := Prod.ext rfl hp.symm
      exact he ▸ hFilled.lower_trace p₀.1
    · have he : (p₀.1,(1 : ℝ)) = p₀ := Prod.ext rfl hp.symm
      exact he ▸ hFilled.upper_trace p₀.1
  obtain ⟨κ,hκ,_,⟨T⟩,hM⟩ := compact_selected_boundary_radial_mark_chain_of_zero_clean_mass
    u (P.subsequence ∘ ξ) (P.strict.comp hξ) (s ∘ ξ) (D' root) top hBrane hp
    (hξT.eventually hData) hw (hc.comp hξT) (fun n ↦ hReal (ξ n))
    C.positive C.width C.width_pos C.width_zero C.separated C.F
    (fun i V hV hVF ↦ (C.tests i V hV hVF).2) C.gaps
    (parent := fun _ ↦ w p₀) tendsto_const_nhds hChild
    (rParent := 1) (rChild := 1) one_pos
    (fun t ht ↦ by
      rw [C.last]
      simpa only [selectedBubbleWindowMap_eq,Function.comp_def,ξ,s,c,p₀,root] using
        (hOut t ⟨ht.1,ht.2.le⟩).comp C.strict.tendsto_atTop)
    (fun t ht ↦ by
      rw [C.first]
      simpa only [selectedBubbleWindowMap_eq,Function.comp_def,ξ,s,c,p₀,root,Pτ,
        PhysicalAffinePacking.refineOriginal,actualPackedBoundaryWidth] using
        (hIn t (one_pos.trans_le ht)).comp C.strict.tendsto_atTop)
  let sel := ξ ∘ κ
  have hSel : StrictMono sel := hξ.comp hκ
  have hMap : selectedBubbleWindowMap u (P.subsequence ∘ ξ) (s ∘ ξ) ∘ κ =
      selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) := by
    funext n z
    simp only [Function.comp_apply,selectedBubbleWindowMap_eq,sel]
  rw [hMap] at T
  exact ⟨⟨sel,hSel,P.strict.comp hSel,C.m,(fun i ↦ C.width i ∘ κ),C.F,T,hM.symm⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_signed_disc_root_occupied_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_signed_disc_root_occupied_attachment
