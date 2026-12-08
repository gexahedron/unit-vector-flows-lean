module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorAdjacentReadout
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostFencedForestReadout

/-! One compact physical interior submission: simultaneous actual
ghost marks and all their true adjacent comparisons on one original
strict selection. Final forest assembly only needs to read its ends. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- The selected compact original sequence supplies actual simultaneous
ordered ghost samples, and actual maximality forces each consecutive
pair to agree. The proofs use the same local datum, physical centre,
signed nearest ancestor, and a single strict ghost selection. -/
theorem compact_actual_maximal_interior_ordered_marks_on_original_selection
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) {m : ℕ} (hm : 0 < m)
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n) (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    (hW0 : w 0 = fun n ↦ |P.scale inner n|)
    {floor : ℕ → ℝ} (hFloorPos : ∀ n, 0 ≤ floor n)
    {C : ℝ} (hFloorCap : ∀ᶠ n in atTop, floor n ≤ C*w 0 n)
    (F : InteriorNeckMiddleIndex m → Finset ℂ) (hF0 : ∀ i, (0 : ℂ) ∈ F i)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, w (Fin.last m) n ≤ U * |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j floor))
    (hLens : ∀ (i : InteriorNeckMiddleIndex m) T, IsCompact T → Disjoint T (F i : Set ℂ) → ∀ k : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (w i.1 n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n k))
    (hClear : let s := a (level (Q.root inner)) ∘ R.select
      ∀ᶠ n in atTop, ball (P.center inner n-(s n:ℂ)) (w (Fin.last m) n) ⊆ OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {x y : X} {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0:ℝ) rParent,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n:ℂ)+((w (Fin.last m) n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ t ≥ rChild,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n:ℂ)+((w 0 n*t:ℝ):ℂ)))) atTop (𝓝 (child t))) :
    let root := Q.root inner
    let s := a (level root) ∘ R.select
    let c (n : ℕ) := P.center inner n-(s n:ℂ)
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      CompactBubbleLocalDatum u (P.subsequence ∘ τ) (s ∘ τ) (D' root) (p root) ∧
      (∀ i, ∀ᶠ n in atTop, MapsTo L (ball (c (τ n)) (w i (τ n)))
        (L '' (OpenC ∩ ball (LInv (p root)) 1))) ∧
      ∃ mark : NativeInteriorOrderedMarkReadout
        (selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ))
        (c ∘ τ) (fun i ↦ w i ∘ τ) univ x y F,
        ∀ k : Fin m, mark.mark k.succ = mark.mark k.castSucc := by
  obtain ⟨τ,hτ,hOrigin,hData',hSource,⟨mark⟩⟩ :=
    compact_assembly_fenced_interior_ordered_native_ghost_readout_of_nearest_forest_parent
      g Q R hMax hActual hCut hNeg hPos inner hm w hw hw₀ hRadial hW0 F hF0 hHierarchy hLens
      hClear hData hB hParent hChild hrParent hOut hIn
  let P' := P.refineOriginal τ hτ
  let Q' := Q.refineOriginal τ hτ
  let R' := R.refineOriginal τ hτ
  let w' (i : Fin (m+1)) := w i ∘ τ
  let floor' := floor ∘ τ
  have hW0' : w' 0 = fun n ↦ |P'.scale inner n| := by
    funext n
    exact congrFun hW0 (τ n)
  have hGap' (i : Fin m) (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop,d n ≠ 0)
      (hLo : RadialBelow (w' i.castSucc) d) (hHi : RadialBelow d (w' i.succ)) :
      ∀ j, RadialBelow (nativeRadialDistance P'.center inner j floor') d ∨
        RadialBelow d (nativeRadialDistance P'.center inner j floor') :=
    native_radial_gap_exclusion_refine (fun j ↦ nativeRadialDistance P.center inner j floor)
      (hw i.castSucc) (hw i.succ) (hRadial _ _ (by change i.val < i.val+1; omega))
      (hGap i) hτ hd hLo hHi
  have hEq := compact_actual_maximal_interior_adjacent_marks_of_ordered_readout
    g Q' R' hMax (hActual.refineOriginal hτ) hCut hNeg hPos inner w'
    (fun i n ↦ hw i (τ n)) (fun i ↦ (hw₀ i).comp hτ.tendsto_atTop)
    (fun i j hij ↦ (hRadial i j hij).comp hτ.tendsto_atTop) hW0'
    (fun n ↦ hFloorPos (τ n)) (hτ.tendsto_atTop.eventually hFloorCap)
    (native_ghost_hierarchy_refineOriginal P hτ inner hHierarchy)
    hGap' hSource hData' (hτ.tendsto_atTop.eventually hB) mark
  exact ⟨τ,hτ,hOrigin,hData',hSource,mark,hEq⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_ordered_marks_on_original_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_ordered_marks_on_original_selection
