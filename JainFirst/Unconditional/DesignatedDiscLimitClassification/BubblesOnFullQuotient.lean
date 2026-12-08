module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbleMass
import all JainFirst.NativeInterface.V2.Boundary

/-! Genuine bubble presence belongs to the original geometric quotient.
It is detected on the exact representative supplying full convergence,
rather than on a separately chosen or re-rooted limit. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

theorem native_bubble_nonempty_iff_of_original_geometric_relation
    {B C : ParametrizedBuilding D J}
    (h : Relation.EqvGen (BuildingReparametrizes D J) B C) :
    (nativeBubbleVertices B).Nonempty ↔ (nativeBubbleVertices C).Nonempty := by
  induction h with
  | rel B C h =>
    obtain ⟨e, _, _, _, _, _, hEnds, _⟩ := h
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨e v,(mem_nativeBubbleVertices C _).2 ?_⟩
      rw [← hEnds v]
      exact (mem_nativeBubbleVertices B v).1 hv
    · rintro ⟨v,hv⟩
      refine ⟨e.symm v,(mem_nativeBubbleVertices B _).2 ?_⟩
      rw [hEnds (e.symm v),e.apply_symm_apply]
      exact (mem_nativeBubbleVertices C v).1 hv
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The class of a bubble-bearing tree, detected independently of the
choice of genuine rooted geometric representative. -/
def HasNativeBubbles (limit : FullBuilding D J) : Prop :=
  Quotient.lift (s := buildingSetoid D J) (fun B ↦ (nativeBubbleVertices B).Nonempty)
    (fun _ _ h ↦ propext (native_bubble_nonempty_iff_of_original_geometric_relation h)) limit

theorem hasNativeBubbles_mk (B : ParametrizedBuilding D J) :
    HasNativeBubbles (Quotient.mk (buildingSetoid D J) B) ↔
      (nativeBubbleVertices B).Nonempty := Iff.rfl

/-- The original quotient's literal full limit witness has native
bubbles whenever the full quotient carries bubbles. The same
representative supplies all the original convergence gauges. -/
theorem fullConverges_actual_bubbled_representative
    {n : ℕ} {X : Fin (n+1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    {u : ℕ → D.Configurations X x z} {limit : FullBuilding D J}
    (h : FullConverges D J X x z u limit) (hBubble : HasNativeBubbles limit) :
    ∃ B : ParametrizedBuilding D J, Quotient.mk (buildingSetoid D J) B = limit ∧
      ParametrizedConverges D J X x z u B ∧ (nativeBubbleVertices B).Nonempty := by
  obtain ⟨B,hB,hConv⟩ := h
  exact ⟨B,hB,hConv,(hasNativeBubbles_mk B).1 (hB.symm ▸ hBubble)⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubble_nonempty_iff_of_original_geometric_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubble_nonempty_iff_of_original_geometric_relation

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.fullConverges_actual_bubbled_representative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.fullConverges_actual_bubbled_representative
