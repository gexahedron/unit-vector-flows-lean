module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleRootPackingNative

/-! All roots are indexed by their genuine finite selected level and
puncture, and their charged physical charts share a single further
refinement of the original ordered levels. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- Each actual root is uniquely keyed by an original ordered level and
a genuine retained physical concentration point on that level. -/
abbrev CompactOrderedRootSite {N : ℕ} (Z : Fin (N+1) → Finset R2) :=
  Σ i : Fin (N+1), (Z i : Type)

/-- Packing of all the actual retained roots, with the identification of
each chart to its exact chosen level/site. The physical original sequence
is the ordered further refinement, not a separate chosen sequence. -/
theorem compact_physical_root_packing_on_ordered_levels
    {Pneg Ppos : StripData Ω} (F : CompactContinuationFamily (E := E) Pneg Ppos)
    (b : HilbertParameters)
    (u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {f : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement f)
    (δ : Fin (N+1) → ℝ) (Z : Fin (N+1) → Finset R2) (v : Fin (N+1) → R2 → X)
    (hWin : ∀ i, NativeSelectedBubbleWindows u S.subsequence (S.centre i) (δ i) univ (Z i) (v i))
    (d : Fin (N+1) → ContinuationData Ω)
    (hData : ∀ i p, p ∈ Z i → CompactBubbleLocalDatum u S.subsequence (S.centre i) (d i) p)
    {B : ℝ} (hB : ∀ n, (u n).energy ≤ B) :
    ∃ (τ : ℕ → ℕ) (hτ : StrictMono τ),
      let S' := S.further τ hτ
      (∀ i, NativeSelectedBubbleWindows u S'.subsequence (S'.centre i) (δ i) univ (Z i) (v i)) ∧
      ∃ (C : ∀ i : CompactOrderedRootSite Z,
        CompactChargedPhysicalRootChart u S'.subsequence (S'.centre i.1) i.2.val),
      ∃ gap > 0,
      ∃ (P : PhysicalAffinePacking u gap (Fintype.card (CompactOrderedRootSite Z)))
        (e : Fin (Fintype.card (CompactOrderedRootSite Z)) ≃ CompactOrderedRootSite Z),
        P.subsequence = S'.subsequence ∧
        (∀ i n, P.center i n = compactRootPhysicalCenter (C (e i)).edge
          (S'.centre (e i).1 n) ((C (e i)).center n)) ∧
        (∀ i n, P.scale i n = compactRootSignedScale (C (e i)).edge ((C (e i)).radius n)) ∧
        (∀ i, P.domain i = compactRootDomain (C (e i)).edge ∧ P.attachment i = ∅ ∧
          P.map i = (C (e i)).physicalMap) := by
  classical
  obtain ⟨τ,hτ,_,hRef,hBub⟩ := compact_physical_packing_roots_on_common_refinement F b u hL hU
    S.subsequence S.strict_subsequence S.centre δ Z v hWin d hData
    (fun _ _ ↦ univ) (fun _ _ ↦ B) (by
      intro i p _
      exact ⟨MeasurableSet.univ,univ_mem,Eventually.of_forall fun n ↦
        ((selected_shifted_bubble_density_control u S.subsequence (S.centre i) n).2.2 univ).trans
          (hB (S.subsequence n))⟩)
  let S' := S.further τ hτ
  have hC (i : CompactOrderedRootSite Z) :
      Nonempty (CompactChargedPhysicalRootChart u S'.subsequence (S'.centre i.1) i.2.val) := by
    exact compact_packing_root_native_chart u S'.subsequence (S'.centre i.1) (d i.1) i.2.val
      (hτ.tendsto_atTop.eventually (hData i.1 i.2.val i.2.property))
      (hBub i.1 i.2.val i.2.property)
  let C (i : CompactOrderedRootSite Z) := Classical.choice (hC i)
  have hi : Injective (fun i : CompactOrderedRootSite Z ↦ (i.1,i.2.val)) := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have h₀ : i = j := congrArg Prod.fst h
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext (congrArg Prod.snd h))
  obtain ⟨gap,hgap,P,e,hP,hPcenter,hPscale,hPcurve⟩ :=
    exists_compact_physical_root_packing_of_charts u S' Sigma.fst (fun i : CompactOrderedRootSite Z ↦ i.2.val)
      hi C
  exact ⟨τ,hτ,hRef,C,gap,hgap,P,e,hP,hPcenter,hPscale,hPcurve⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_physical_root_packing_on_ordered_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_physical_root_packing_on_ordered_levels
