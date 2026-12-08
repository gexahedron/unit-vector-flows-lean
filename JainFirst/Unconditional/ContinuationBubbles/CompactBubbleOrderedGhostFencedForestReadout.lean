module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostFencedReadout
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostNearestGeometry

/-! True interior compact ghost readout at a boundary-root or interior
root. The exact original source clearance and nearest signed-parent
geometry are both preserved. -/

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

/-- Actual compact forest caller: either the inner chart is a root or
the actual outer width is bounded by the absolute signed width of
the literal nearest represented parent. The root case needs no parent
witness; the descendant case inherits ancestor control from that parent. -/
theorem compact_assembly_fenced_interior_ordered_native_ghost_readout_of_nearest_forest_parent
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
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop, w (Fin.last m) n ≤ C * |P.scale j n|)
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
  have hAd := native_ordered_ghost_ancestor_control_of_nearest_outer (P := P) inner w hw hRadial hHierarchy
  exact compact_assembly_fenced_interior_ordered_native_ghost_readout
    g Q R hMax hActual hCut hNeg hPos inner hm w hw hw₀ hRadial hW0 F hF0 hAd hLens hClear hData hB
    hParent hChild hrParent hOut hIn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_assembly_fenced_interior_ordered_native_ghost_readout_of_nearest_forest_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_assembly_fenced_interior_ordered_native_ghost_readout_of_nearest_forest_parent
