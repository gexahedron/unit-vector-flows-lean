module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostReadout
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleActualFencedCleanLens

/-! The compact paper ghost caller with literal interior clearance.
The coarse root may be on a strip edge; fixed clean interior lens
masses are still proved by actual-map maximality. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StableExtraction StripCompactness ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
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

/-- The actual ordered interior ghost marks with genuine source
clearance. The coarse compact anchor need not itself be interior.
All original proof selections and the fixed or signed local equation
are unchanged. -/
theorem compact_assembly_fenced_interior_ordered_native_ghost_readout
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
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n)
    (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    (hW0 : w 0 = fun n ↦ |P.scale inner n|)
    (F : InteriorNeckMiddleIndex m → Finset ℂ) (hF0 : ∀ i, (0 : ℂ) ∈ F i)
    (hAd : ∀ (i : InteriorNeckMiddleIndex m) j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ w i.1 n/P.scale j n) atTop (𝓝 0))
    (hLens : ∀ (i : InteriorNeckMiddleIndex m) T, IsCompact T → Disjoint T (F i : Set ℂ) → ∀ k : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (w i.1 n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n k))
    (hClear : ∀ᶠ n in atTop,
      ball (P.center inner n-((a (level (Q.root inner)) ∘ R.select) n : ℂ))
        (w (Fin.last m) n) ⊆ OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {x y : X} {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n : ℂ)+(w (Fin.last m) n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ t ≥ rChild,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n : ℂ)+(w 0 n*t : ℝ)))) atTop (𝓝 (child t))) :
    let root := Q.root inner
    let s := a (level root) ∘ R.select
    let c (n : ℕ) := P.center inner n-(s n : ℂ)
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      CompactBubbleLocalDatum u (P.subsequence ∘ τ) (s ∘ τ) (D' root) (p root) ∧
      (∀ i, ∀ᶠ n in atTop, MapsTo L (ball (c (τ n)) (w i (τ n)))
        (L '' (OpenC ∩ ball (LInv (p root)) 1))) ∧
      Nonempty (NativeInteriorOrderedMarkReadout
        (selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ))
        (c ∘ τ) (fun i ↦ w i ∘ τ) univ x y F) := by
  refine compact_selected_interior_ordered_native_ghost_readout_of_clean_lens_mass
    g Q R hActual.shapes.anchors inner hm w hw hw₀ hRadial F hClear hData ?_
    hParent hChild hrParent hOut hIn
  intro i T hT hTF
  have hLo : (0 : Fin (m+1)) < i.1 := Fin.pos_iff_ne_zero.2 i.2.1
  have hSmall : Tendsto (fun n ↦ P.scale inner n/w i.1 n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ P.scale inner n/w i.1 n)).2
    have h := hRadial _ _ hLo
    change Tendsto (fun n ↦ w 0 n/w i.1 n) atTop (𝓝 0) at h
    rw [hW0] at h
    refine h.congr fun n ↦ ?_
    change |P.scale inner n| / w i.1 n = |P.scale inner n / w i.1 n|
    rw [abs_div,abs_of_pos (hw i.1 n)]
  let s := a (level (Q.root inner)) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n : ℂ)
  have hSource (U : Set ℂ) (hU : IsCompact U) :
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (w i.1 n)) U OpenC := by
    have hRatio := hRadial i.1 (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) i.2.2)
    filter_upwards [hClear,interior_neck_lens_compact_eventually_in_outer_ball
      (c := c) (hw i.1) (hw (Fin.last m)) hRatio (show (0:ℝ) < 1 by norm_num) hU] with n hn hC
    exact hC.mono_right (by simpa only [one_mul] using hn)
  exact compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero
    g Q R hMax hActual hCut hNeg hPos inner (hw i.1) (hw₀ i.1) hSmall (hAd i)
    (F i) (hF0 i) (hLens i) hSource hData hB hT hTF

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_assembly_fenced_interior_ordered_native_ghost_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_assembly_fenced_interior_ordered_native_ghost_readout
