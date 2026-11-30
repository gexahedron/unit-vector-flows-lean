module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCentralSplit
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StableDiscs
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily

/-! A split of one actual two-marked arm disc in the Maslov-four sector.
Both original marks stay on their designated components. Precisely one
new boundary node connects the two components. -/

public noncomputable section

open Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

open MorseCarriers OrdinaryUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Λ" => IntegralTrineRelativeSecondHomology

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

/-- False denotes the exterior output, and true the exterior input. -/
@[expose] def armExteriorMark (input : Bool) : Fin 2 := if input then 1 else 0

@[expose] def armNodeMark (input : Bool) : Fin 2 := if input then 0 else 1

theorem armExteriorMark_ne_node (input : Bool) : armExteriorMark input ≠ armNodeMark input := by
  cases input <;> decide

@[expose] def armSplitChild (outputChild input : Bool) : Bool :=
  if input then !outputChild else outputChild

@[expose] def armSplitSpecialCount (T : MarkedDiscTree triangle J) (marks : Bool → TreeMark T)
    (v : Fin (T.nodes + 1)) : ℕ :=
  (∑ j : Bool, if (marks j).1 = v then 1 else 0) +
    ∑ e : Fin T.nodes ⊕ Fin T.nodes, if e.elim T.parent Fin.succ = v then 1 else 0

/-- A genuine two-disc split with one original mark on each component.
Stability counts the two original marks and the actual boundary flags. -/
structure OrderedArmSplit (J : SmoothAlmostComplexStructure triangleModel TrineProduct) where
  tree : MarkedDiscTree triangle J
  nodes_one : tree.nodes = 1
  edge : Fin tree.nodes
  outputChild : Bool
  disc : Bool → HolomorphicDisc triangleModel triangle J
  component_eq : ∀ input,
    tree.component (splitVertex tree edge (armSplitChild outputChild input)) = .disc (disc input)
  exterior : Bool → TreeMark tree
  output_mark : exterior false = ⟨tree.markedVertex, tree.mark⟩
  exterior_vertex : ∀ input, (exterior input).1 =
    splitVertex tree edge (armSplitChild outputChild input)
  marks : Bool → Fin 2 ↪ discBoundary
  mark_exterior : ∀ input, ((marks input (armExteriorMark input) : ℂ) : OnePoint ℂ) =
    ((exterior input).2 : OnePoint ℂ)
  mark_node : ∀ input, ((marks input (armNodeMark input) : ℂ) : OnePoint ℂ) =
    splitNode tree edge (armSplitChild outputChild input)
  stable : ∀ v (u : HolomorphicDisc triangleModel triangle J),
    tree.component v = .disc u → ¬ u.val.Nonconstant → 3 ≤ armSplitSpecialCount tree exterior v
  maslov_four : trineRelativeMaslov tree.relClass = 4

/-- The ordinary zero-length internal arm boundary at total Maslov four. -/
structure ZeroTimeBeadPair (J : SmoothAlmostComplexStructure triangleModel TrineProduct) where
  bead : Bool → Bead J
  attach : (bead false).eval 1 = (bead true).eval 0
  maslov_two : ∀ input, trineRelativeMaslov (bead input).relClass = 2

namespace ZeroTimeBeadPair

variable (a : ZeroTimeBeadPair J)

@[expose] def exteriorEval (input : Bool) : TrineLevel :=
  (a.bead input).eval (armExteriorMark input)

@[expose] def relClass : Λ := (a.bead false).relClass + (a.bead true).relClass

theorem zero_flow (d : ProjectiveDiffeomorph) :
    (cupInputField_adapted d).flow 0 ((a.bead false).eval 1) = (a.bead true).eval 0 := by
  simpa only [Flow.map_zero_apply] using a.attach

end ZeroTimeBeadPair

namespace OrderedArmSplit

variable (s : OrderedArmSplit J)

@[expose] def vertex (input : Bool) : Fin (s.tree.nodes + 1) :=
  splitVertex s.tree s.edge (armSplitChild s.outputChild input)

theorem vertices_ne : s.vertex false ≠ s.vertex true := by
  have hlt := (s.tree.parent_lt s.edge).ne
  cases h : s.outputChild
  · simpa [vertex, splitVertex, splitFlag, armSplitChild, h] using hlt
  · simpa [vertex, splitVertex, splitFlag, armSplitChild, h] using hlt.symm

private theorem vertex_cases (v : Fin (s.tree.nodes + 1)) :
    v = s.vertex false ∨ v = s.vertex true := by
  by_contra! h
  have h₁ : v.val ≠ (s.vertex false).val := fun hv ↦ h.1 (Fin.ext hv)
  have h₂ : v.val ≠ (s.vertex true).val := fun hv ↦ h.2 (Fin.ext hv)
  have h₃ : (s.vertex false).val ≠ (s.vertex true).val := fun hv ↦ s.vertices_ne (Fin.ext hv)
  have hv := v.isLt
  have ho := (s.vertex false).isLt
  have hi := (s.vertex true).isLt
  have hn := s.nodes_one
  omega

private theorem oneIncidentFlag (v : Fin (s.tree.nodes + 1)) :
    (∑ e : Fin s.tree.nodes ⊕ Fin s.tree.nodes,
      if e.elim s.tree.parent Fin.succ = v then (1 : ℕ) else 0) = 1 := by
  let _ : Unique (Fin s.tree.nodes) := ⟨⟨s.edge⟩, fun i ↦ Fin.ext (by
    change i.val = s.edge.val
    have hi := i.isLt
    have hj := s.edge.isLt
    have hn := s.nodes_one
    omega)⟩
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  change (if s.tree.parent s.edge = v then 1 else 0) + (if s.edge.succ = v then 1 else 0) = 1
  have hn := (s.tree.parent_lt s.edge).ne
  rcases s.vertex_cases v with rfl | rfl <;> cases h : s.outputChild <;>
    simp [vertex, splitVertex, splitFlag, armSplitChild, h, hn, hn.symm]

theorem specialCount (input : Bool) :
    armSplitSpecialCount s.tree s.exterior (s.vertex input) = 2 := by
  unfold armSplitSpecialCount
  rw [s.oneIncidentFlag]
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hb, Finset.sum_insert (by simp), Finset.sum_singleton]
  have ho : (s.exterior false).1 = s.vertex false := s.exterior_vertex false
  have hi : (s.exterior true).1 = s.vertex true := s.exterior_vertex true
  rw [ho, hi]
  cases input
  · simp [s.vertices_ne.symm]
  · simp [s.vertices_ne]

/-- Both nominally two-marked stable discs are actual nonconstant maps. -/
theorem nonconstant (input : Bool) : (s.disc input).val.Nonconstant := by
  by_contra hn
  have h := s.stable (s.vertex input) (s.disc input) (s.component_eq input) hn
  rw [s.specialCount] at h
  omega

/-- Each native exterior marking is distinct from its actual node flag. -/
theorem exterior_ne_node (input : Bool) :
    ((s.exterior input).2 : OnePoint ℂ) ≠ splitNode s.tree s.edge (armSplitChild s.outputChild input) := by
  intro h
  have hp := (s.mark_exterior input).trans (h.trans (s.mark_node input).symm)
  exact armExteriorMark_ne_node input ((s.marks input).injective
    (Subtype.ext (OnePoint.coe_injective hp)))

theorem tree_relClass :
    s.tree.relClass = (s.disc false).val.relClass + (s.disc true).val.relClass := by
  have hv : (Finset.univ : Finset (Fin (s.tree.nodes + 1))) = {s.vertex false, s.vertex true} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact s.vertex_cases v
  unfold MarkedDiscTree.relClass
  rw [hv, Finset.sum_insert (by simpa only [Finset.mem_singleton] using s.vertices_ne), Finset.sum_singleton]
  rw [show s.tree.component (s.vertex false) = .disc (s.disc false) from s.component_eq false,
    show s.tree.component (s.vertex true) = .disc (s.disc true) from s.component_eq true]
  rfl

theorem component_maslovTwo (hJ : trineProductForm.Tames J) (input : Bool) :
    trineRelativeMaslov (s.disc input).val.relClass = 2 := by
  have h := s.maslov_four
  rw [s.tree_relClass, map_add] at h
  have h₀ := triangleDisc_two_le_maslov hJ _ (s.nonconstant false)
  have h₁ := triangleDisc_two_le_maslov hJ _ (s.nonconstant true)
  let m₀ : ℤ := trineRelativeMaslov (s.disc false).val.relClass
  let m₁ : ℤ := trineRelativeMaslov (s.disc true).val.relClass
  change m₀ + m₁ = (4 : ℤ) at h
  change (2 : ℤ) ≤ m₀ at h₀
  change (2 : ℤ) ≤ m₁ at h₁
  cases input
  · change m₀ = (2 : ℤ); omega
  · change m₁ = (2 : ℤ); omega

@[expose] def marked (input : Bool) : MarkedDisc (L := triangle) J 2 (s.disc input).val.relClass :=
  ⟨s.disc input, rfl, s.marks input⟩

@[expose] def bead (hJ : trineProductForm.Tames J) (input : Bool) : Bead J :=
  ⟨(s.disc input).val.relClass, Quotient.mk _ (s.marked input), by
    intro hz
    have hm := s.component_maslovTwo hJ input
    rw [hz, map_zero] at hm
    change (0 : ℤ) = 2 at hm
    omega⟩

theorem bead_eval (hJ : trineProductForm.Tames J) (input : Bool) (i : Fin 2) :
    (s.bead hJ input).eval i = (s.disc input).val.eval (s.marks input i) := by
  unfold Bead.eval bead
  rfl

private theorem actualNode_eval :
    (s.tree.component (s.vertex false)).toFun
      (splitNode s.tree s.edge (armSplitChild s.outputChild false)) =
    (s.tree.component (s.vertex true)).toFun
      (splitNode s.tree s.edge (armSplitChild s.outputChild true)) := by
  cases h : s.outputChild
  · simpa [vertex, splitVertex, splitNode, splitFlag, armSplitChild, h] using s.tree.node_eq s.edge
  · simpa [vertex, splitVertex, splitNode, splitFlag, armSplitChild, h] using (s.tree.node_eq s.edge).symm

theorem attach (hJ : trineProductForm.Tames J) :
    (s.bead hJ false).eval 1 = (s.bead hJ true).eval 0 := by
  have h := s.actualNode_eval
  rw [← s.mark_node false, ← s.mark_node true] at h
  rw [show s.tree.component (s.vertex false) = .disc (s.disc false) from s.component_eq false,
    show s.tree.component (s.vertex true) = .disc (s.disc true) from s.component_eq true] at h
  apply Subtype.ext
  rw [s.bead_eval, s.bead_eval]
  exact h

/-- Cut the native node into the two actual ordinary unary beads. -/
@[expose] def toZeroTime (hJ : trineProductForm.Tames J) : ZeroTimeBeadPair J :=
  ⟨s.bead hJ, s.attach hJ, fun input ↦ s.component_maslovTwo hJ input⟩

theorem exteriorEval_toZeroTime (hJ : trineProductForm.Tames J) (input : Bool) :
    (s.toZeroTime hJ).exteriorEval input = (s.exterior input).eval := by
  apply Subtype.ext
  let p : OnePoint ℂ := (s.exterior input).2
  change ((s.bead hJ input).eval (armExteriorMark input) : TrineProduct) =
    (s.tree.component (s.exterior input).1).toFun p
  rw [s.bead_eval]
  have hv : (s.exterior input).1 = s.vertex input := s.exterior_vertex input
  rw [hv, show s.tree.component (s.vertex input) = .disc (s.disc input) from s.component_eq input]
  change (s.disc input).val (s.marks input (armExteriorMark input)) =
    (StableDiscComponent.disc (s.disc input)).toFun p
  rw [← show ((s.marks input (armExteriorMark input) : ℂ) : OnePoint ℂ) = p from s.mark_exterior input]
  rfl

theorem outputEval_toZeroTime (hJ : trineProductForm.Tames J) :
    (s.toZeroTime hJ).exteriorEval false = s.tree.eval := by
  rw [s.exteriorEval_toZeroTime, s.output_mark]
  rfl

theorem relClass_toZeroTime (hJ : trineProductForm.Tames J) :
    (s.toZeroTime hJ).relClass = s.tree.relClass :=
  s.tree_relClass.symm

end OrderedArmSplit

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
