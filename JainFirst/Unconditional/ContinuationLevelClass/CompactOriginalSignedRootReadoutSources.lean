module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootDisc
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalSignedRootSources
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactCleanChain

/-! Retain the actual compact signed root's original clean-band source
witnesses and complete ordered readout, including every intermediate
mark. The construction keeps the selected original packing and maps. -/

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

/-- Every mark in the supplied compact signed readout equals its
original outer endpoint. The same band's actual strict-gap ring tests
are used; the readout and its selector are not replaced. -/
theorem CompactOriginalSignedRootCleanBands.marks_eq_of_original_gap_mass
    {P : PhysicalAffinePacking u δP N} {top : Bool} {q : R2}
    {s : ℕ → ℝ} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (C : CompactOriginalSignedRootCleanBands P top q s c ε ρ)
    (D₀ : ContinuationData Ω)
    (hBrane : CompactRemovalBraneAt (if top then L₁ else L₀))
    (hq : q.2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence s D₀ q)
    (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n,(c n).im = 0)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {x y : X}
    (Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top q)
      (selectedBubbleWindowMap u (P.subsequence ∘ C.select ∘ τ) (s ∘ C.select ∘ τ))
      (c ∘ C.select ∘ τ) (fun i ↦ C.width i ∘ τ) univ
      (if top then L₁ else L₀) x y C.F) :
    ∀ k,Rmark.mark k = x := by
  have hSel := C.strict.comp hτ
  have hEdge (i : Fin C.m) : Rmark.mark i.castSucc = Rmark.mark i.succ := by
    have h0 : i.succ ≠ 0 := Fin.succ_ne_zero _
    have hNotLast : i.castSucc ≠ Fin.last C.m := by
      intro heq
      have he := congrArg Fin.val heq
      change i.val = C.m at he
      omega
    obtain ⟨f,_,hfLim,b,hb,hfRay⟩ := Rmark.outer i.succ h0
    obtain ⟨f',_,hf'Lim,a,hf'Ray⟩ := Rmark.inner i.castSucc hNotLast
    symm
    exact compact_boundary_neck_marks_equal_of_original_clean_ring_mass_on_actual_rays u
      (P.subsequence ∘ C.select ∘ τ) (s ∘ C.select ∘ τ) D₀ top hBrane hq
      (hSel.tendsto_atTop.eventually hData) (Rmark.label i.succ h0)
      (c := c ∘ C.select ∘ τ) (ε := C.width i.castSucc ∘ τ) (ρ := C.width i.succ ∘ τ)
      (hc.comp hSel.tendsto_atTop)
      (fun n ↦ C.width_pos _ (τ n)) (fun n ↦ C.width_pos _ (τ n))
      ((C.width_zero _).comp hτ.tendsto_atTop) ((C.width_zero _).comp hτ.tendsto_atTop)
      ((C.separated _ _ (by change i.val < i.val+1; omega)).comp hτ.tendsto_atTop)
      (fun n ↦ hcR (C.select (τ n))) hfLim hf'Lim hb hfRay hf'Ray
      (fun ψ d hψ hd hd₀ hSmall hLarge ↦ C.gaps i (τ ∘ ψ) d
        (hτ.comp hψ) hd hd₀ hSmall hLarge)
  have hMarks (k : Fin (C.m+1)) : Rmark.mark k = Rmark.mark 0 := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact (hEdge k).symm.trans ih
  intro k
  exact (hMarks k).trans ((hMarks (Fin.last C.m)).symm.trans Rmark.last)

/-- The actual compact signed root construction retains its clean bands,
the exact physical sources of their finite fences, and the same readout
whose every mark is the value of the original filled level. This is an
endpoint packet; arbitrary probes above the outer endpoint remain a
separate outer-annulus step. -/
theorem compact_original_signed_disc_root_readout_with_sources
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
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ) (hτ : StrictMono τ),
      (∀ n,0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      RadialBelow (actualPackedBoundaryWidth (P.scale inner) ∘ τ) ρ ∧
      let Pτ := P.refineOriginal τ hτ
      ∃ (C : CompactOriginalSignedRootCleanBands Pτ top (p root) (s ∘ τ) (c ∘ τ)
          (actualPackedBoundaryWidth (Pτ.scale inner)) ρ)
        (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ),
        (∀ i j, IntermediateLensOldChart (Pτ.center inner ∘ C.select)
          (Pτ.center j ∘ C.select) (C.width i.1) (Pτ.scale j ∘ C.select)
          (Pτ.attachment j) (points i j)) ∧
        (∀ i z,z ∈ C.F i ↔ z = 0 ∨
          ∃ j,points i j = some (compactBoundaryPhysicalOffset top z)) ∧
        ∃ (κ : ℕ → ℕ),StrictMono κ ∧ StrictMono (P.subsequence ∘ τ ∘ C.select ∘ κ) ∧
        ∃ Rmark : NativeSignedBoundaryOrderedMarkReadout (boundarySourceAffine top (p root))
          (selectedBubbleWindowMap u (P.subsequence ∘ τ ∘ C.select ∘ κ)
            (s ∘ τ ∘ C.select ∘ κ))
          (c ∘ τ ∘ C.select ∘ κ) (fun i ↦ C.width i ∘ κ)
          univ (if top then L₁ else L₀) (w (p root)) (Q.terminal inner).payload.attachmentValue C.F,
          ∀ i,Rmark.mark i = w (p root) := by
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
  obtain ⟨C,points,hSources,hF⟩ := exists_compact_original_signed_root_clean_bands_with_sources
    g Qτ Rτ hMax (oldActual.refineOriginal hτ) inner top hEdge hRoot' hL hU hCut hNeg hPos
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
  obtain ⟨κ,hκ,_,⟨T⟩⟩ := compact_selected_boundary_ordered_readout_of_zero_clean_mass
    u (P.subsequence ∘ ξ) (P.strict.comp hξ) (s ∘ ξ) (D' root) top hBrane hp
    (hξT.eventually hData) hw (hc.comp hξT) (fun n ↦ hReal (ξ n))
    C.positive C.width C.width_pos C.width_zero C.separated C.F
    (fun i V hV hVF ↦ (C.tests i V hV hVF).2)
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
  have hMarks : ∀ i,T.mark i = w p₀ :=
    C.marks_eq_of_original_gap_mass (D' root) hBrane hp
      (hτ.tendsto_atTop.eventually hData) (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hReal (τ n)) κ hκ T
  exact ⟨τ,ρ,hτ,hρ,hρ₀,hWidth,C,points,hSources,hF,κ,hκ,P.strict.comp hSel,T,hMarks⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.marks_eq_of_original_gap_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalSignedRootCleanBands.marks_eq_of_original_gap_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_signed_disc_root_readout_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_signed_disc_root_readout_with_sources
