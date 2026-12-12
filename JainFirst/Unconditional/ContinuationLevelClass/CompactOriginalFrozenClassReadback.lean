module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalFrozenCoefficientLabels
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction

/-!
# Exact compact node classes in the unchanged fixed pair

Every compact root has the same literal lower and upper label. The
coefficient view therefore leaves each payload unchanged. The actual
all-site extraction's separate root and payload correspondences identify
the result with the very original terminal payload, not merely a node
having the same root name.
-/

@[expose] public noncomputable section

open CategoryTheory Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [Fintype E]

local notation "Ambient" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

private theorem coefficientLabels_same_pair
    {Dloc : ContinuationData Ω} {q : R2} {L₀ L₁ : Set Ambient}
    (hL : L₀ ⊆ L₀) (hU : L₁ ⊆ L₁)
    (v : NativeFrozenBubblePayload Dloc q L₀ L₁) :
    v.coefficientLabels hL hU = v := by
  cases v with
  | sphere s hn ha => rfl
  | disc top hp d hn ha =>
      cases top <;> rfl

private theorem frozenClass_eq_of_same_indexed_payload
    {ι : Type} {data : ι → ContinuationData Ω} {site : ι → R2}
    {L₀ L₁ : Set Ambient} {N : ℕ}
    {r₁ r₂ : Fin N → ι} (hr : r₁ = r₂)
    (v₁ : ∀ i,NativeFrozenBubblePayload (data (r₁ i)) (site (r₁ i)) L₀ L₁)
    (v₂ : ∀ i,NativeFrozenBubblePayload (data (r₂ i)) (site (r₂ i)) L₀ L₁)
    (hv : HEq v₁ v₂) (i : Fin N) :
    (v₁ i).frozenLabelledClass = (v₂ i).frozenLabelledClass := by
  subst r₂
  exact congrArg NativeFrozenBubblePayload.frozenLabelledClass
    (congrFun (eq_of_heq hv) i)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

namespace CompactOriginalAllSiteExtraction

/-- In the compact comparison, coefficient membership is literally the
same pair; its node class equals the original fixed-pair insertion. -/
theorem coefficientNodeClass_eq_fixedPairNodeClass
    (X : CompactOriginalAllSiteExtraction W) (i : Fin X.chosen.size) :
    X.trees.coefficientNodeClass (fun _ _ hz ↦ hz) (fun _ _ hz ↦ hz) i =
      X.trees.fixedPairNodeClass (fun _ ↦ rfl) (fun _ ↦ rfl) i := by
  rw [OriginalRescaledMatchedBubbleTrees.coefficientNodeClass,coefficientLabels_same_pair]
  rfl

/-- The class is that of the same original terminal payload. Both the
root equality and the full payload HEq retained by X are used. -/
theorem coefficientNodeClass_eq_original_payload
    (X : CompactOriginalAllSiteExtraction W) (i : Fin X.chosen.size) :
    X.trees.coefficientNodeClass (fun _ _ hz ↦ hz) (fun _ _ hz ↦ hz) i =
      (X.chosen.payload.terminal i).payload.frozenLabelledClass := by
  rw [OriginalRescaledMatchedBubbleTrees.coefficientNodeClass,coefficientLabels_same_pair]
  exact frozenClass_eq_of_same_indexed_payload
    (data := fun j : W.Site ↦ W.datum j.1) (site := fun j : W.Site ↦ j.2.val) X.root_exact
    X.trees.forest.bubble (fun j ↦ (X.chosen.payload.terminal j).payload) X.payload_exact i

/-- The complete node sum stays in the original fixed labelled group. -/
theorem coefficient_sum_eq_fixedPairBubbleClasses
    (X : CompactOriginalAllSiteExtraction W) :
    (∑ i,X.trees.coefficientNodeClass (fun _ _ hz ↦ hz) (fun _ _ hz ↦ hz) i) =
      X.trees.fixedPairBubbleClasses (fun _ ↦ rfl) (fun _ ↦ rfl) := by
  unfold OriginalRescaledMatchedBubbleTrees.fixedPairBubbleClasses
  exact Finset.sum_congr rfl (fun i _ ↦ X.coefficientNodeClass_eq_fixedPairNodeClass i)

end CompactOriginalAllSiteExtraction
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.coefficientNodeClass_eq_fixedPairNodeClass
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.coefficientNodeClass_eq_original_payload
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.coefficient_sum_eq_fixedPairBubbleClasses
