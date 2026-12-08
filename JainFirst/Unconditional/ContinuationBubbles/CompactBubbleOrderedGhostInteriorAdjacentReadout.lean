module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorMaximalGap

/-! Read all actual compact interior adjacent comparisons directly from
the simultaneous original ghost packet. Neither the sampled marks nor
the retained sequence is reselected for the statement of equality. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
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

/-- On one actual packed original selection, all adjacent fixed ghost
and endpoint marks agree across genuine unoccupied interior gaps.
The true outer ball of each comparison comes from the already
submitted ordered readout. A single bound on the literal nearest
parent furnishes every local ancestor control needed for maximality. -/
theorem compact_actual_maximal_interior_adjacent_marks_of_ordered_readout
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) {m : ℕ}
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n) (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    (hW0 : w 0 = fun n ↦ |P.scale inner n|)
    {floor : ℕ → ℝ} (hFloorPos : ∀ n, 0 ≤ floor n)
    {C : ℝ} (hFloorCap : ∀ᶠ n in atTop, floor n ≤ C*w 0 n)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, w (Fin.last m) n ≤ U * |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j floor))
    (hClear : let s := a (level (Q.root inner)) ∘ R.select
      ∀ i, ∀ᶠ n in atTop, MapsTo L (ball (P.center inner n-(s n:ℂ)) (w i n))
        (L '' (OpenC ∩ ball (LInv (p (Q.root inner))) 1)))
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {x y : X} {F : InteriorNeckMiddleIndex m → Finset ℂ}
    (hMark : NativeInteriorOrderedMarkReadout
      (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select))
      (fun n ↦ P.center inner n-((a (level (Q.root inner)) ∘ R.select) n:ℂ)) w univ x y F) :
    ∀ k : Fin m, hMark.mark k.succ = hMark.mark k.castSucc := by
  have hLe {i j : Fin (m+1)} (hij : i ≤ j) : ∀ᶠ n in atTop, w i n ≤ w j n := by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Eventually.of_forall fun _ ↦ le_rfl
    · have hT : Tendsto (fun n ↦ w i n/w j n) atTop (𝓝 0) := hRadial _ _ h
      filter_upwards [hT.eventually (Iio_mem_nhds one_pos)] with n hn
      have hN : w i n < w j n := by simpa only [one_mul] using (div_lt_iff₀ (hw j n)).1 hn
      exact hN.le
  intro k
  have hOrd : k.castSucc < k.succ := by
    change k.val < k.val+1
    omega
  have hK0 : k.succ ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change k.val+1 = 0 at hh
    omega
  have hKL : k.castSucc ≠ Fin.last m := by
    exact ne_of_lt (hOrd.trans_le (Fin.le_last _))
  obtain ⟨parent,_,hPar,rParent,hrP,hOut⟩ := hMark.outer k.succ hK0
  obtain ⟨child,_,hChild,rChild,hIn⟩ := hMark.inner k.castSucc hKL
  have hNonnegative : (0 : Fin (m+1)) ≤ k.castSucc := Fin.le_iff_val_le_val.2 (by simp)
  have hLow : ∀ᶠ n in atTop, max |P.scale inner n| (floor n) ≤ max C 1*w k.castSucc n := by
    filter_upwards [hFloorCap,hLe hNonnegative] with n hn hW
    apply max_le
    · calc
        |P.scale inner n| = w 0 n := (congrFun hW0 n).symm
        _ ≤ w k.castSucc n := hW
        _ = 1*w k.castSucc n := (one_mul _).symm
        _ ≤ max C 1*w k.castSucc n := mul_le_mul_of_nonneg_right (le_max_right _ _) (hw k.castSucc n).le
    · calc
        floor n ≤ C*w 0 n := hn
        _ ≤ max C 1*w 0 n := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw 0 n).le
        _ ≤ max C 1*w k.castSucc n := mul_le_mul_of_nonneg_left hW (zero_le_one.trans (le_max_right _ _))
  have hHier := hHierarchy.imp id (fun ⟨j,hj,U,hU⟩ ↦
    show ∃ j, immediateNativeAncestor P inner j ∧
      ∃ U : ℝ, ∀ᶠ n in atTop, w k.succ n ≤ U * |P.scale j n| from
    ⟨j,hj,U,by
      filter_upwards [hLe (Fin.le_last k.succ),hU] with n hn hm
      exact hn.trans hm⟩)
  have hClr : let s := a (level (Q.root inner)) ∘ R.select
      ∀ᶠ n in atTop, ball (P.center inner n-(s n:ℂ)) (w k.succ n) ⊆ OpenC := by
    filter_upwards [hClear k.succ] with n hn z hz
    obtain ⟨a,ha,he⟩ := hn hz
    have heq : a = z := Complex.equivRealProdCLM.injective he
    exact heq ▸ ha.1
  exact compact_actual_maximal_interior_empty_gap_marks_equal g Q R hMax hActual hCut hNeg hPos inner
    (hw k.castSucc) (hw k.succ) (hw₀ k.castSucc) (hw₀ k.succ) (hRadial _ _ hOrd)
    hFloorPos hLow hHier (hGap k) hClr hData hB hPar hChild hrP hOut hIn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_adjacent_marks_of_ordered_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_adjacent_marks_of_ordered_readout
