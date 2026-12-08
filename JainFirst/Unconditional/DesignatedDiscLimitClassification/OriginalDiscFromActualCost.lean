module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.OriginalDiscFromMainChain

/-! Select and prune the actual disc from one and the same given native
building and physical ordered chain. This eliminates the saturated
first-disc threshold and the empty main-chain energy budget without
reducing the selected geometry or its Fredholm chart. The classification
predicate is retained on the very disc that is pruned from the building. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem native_pruned_classified_disc_from_actual_cost
    {a b : O} (hab : a ≠ b) {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hU : JainFirst.Unconditional.Extraction.UnaryMarkedStripData D)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1)
    (C : NativeBubbledMainChain (a := a) (b := b) B input output)
    (IsDesignated : ∀ k : O, HolomorphicDisc I (L k) (J k) → Prop)
    {massBound : ℝ}
    (hCost : massBound ≤ nativeBubbleMass B)
    (hBudget : massBound ≤ nativeBubbleMass B →
      nativeBubbleMass B = massBound ∧ ∀ i, (C.strip i).energy = 0)
    (hDisc : nativeBubbleMass B ≤ massBound →
      ∃ (v : Fin (B.val.edges+1)) (k : O) (d : HolomorphicDisc I (L k) (J k)),
        B.val.component v = .disc k d ∧ IsDesignated k d ∧ (k = a ∨ k = b) ∧
          ∀ w, w ≠ v → w ∈ nativeBubbleVertices B → NativeConstantComponent (B.val.component w)) :
    input = output ∧
      ∃ (v : Fin (B.val.edges+1)) (k : O) (d : HolomorphicDisc I (L k) (J k)),
        IsDesignated k d ∧ (k = a ∨ k = b) ∧ Nonempty (NativeOneDiscShape B a b k d v) := by
  obtain ⟨hMass,hZero⟩ := hBudget hCost
  obtain ⟨v,k,d,hd,hDes,hSide,hOther⟩ := hDisc hMass.le
  obtain ⟨hDiag,hShape⟩ := native_pruned_exact_disc_from_original_chain
    hab h hU hNoOne C hZero hd hOther
  exact ⟨hDiag,v,k,d,hDes,hSide,hShape⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_pruned_classified_disc_from_actual_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_pruned_classified_disc_from_actual_cost
