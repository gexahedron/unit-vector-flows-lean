module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCoreNormalize
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinarySphereBoundary
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBinaryArms
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StableDiscs
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily

/-! The ordered split of an actual central disc at one boundary node.
The original exterior marks, flags, component maps, stability, and
integral class are read from the native tree. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

open MorseCarriers OrdinaryUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Λ" => IntegralTrineRelativeSecondHomology

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

/-- The bead marking at the node. On the output arm it is the input
of the bead, while on each input arm it is the output of the bead. -/
@[expose] def nodeBeadMark (port : Fin 3) : Fin 2 := if port = 0 then 1 else 0

/-- The marking that survives on the original exterior arm. -/
@[expose] def outerBeadMark (port : Fin 3) : Fin 2 := if port = 0 then 0 else 1

theorem nodeBeadMark_ne_outer (port : Fin 3) : nodeBeadMark port ≠ outerBeadMark port := by
  fin_cases port <;> decide

@[expose] def splitFlag {n : ℕ} (edge : Fin n) (child : Bool) : Fin n ⊕ Fin n :=
  if child then .inr edge else .inl edge

@[expose] def splitVertex (T : MarkedDiscTree triangle J) (edge : Fin T.nodes)
    (child : Bool) : Fin (T.nodes + 1) :=
  (splitFlag edge child).elim T.parent Fin.succ

@[expose] def splitNode (T : MarkedDiscTree triangle J) (edge : Fin T.nodes)
    (child : Bool) : OnePoint ℂ :=
  T.flag (splitFlag edge child)

/-- The number of actual boundary special points at a vertex of this
all-disc, single-boundary-node source. -/
@[expose] def splitSpecialCount (T : MarkedDiscTree triangle J) (marks : Fin 3 → TreeMark T)
    (v : Fin (T.nodes + 1)) : ℕ :=
  (∑ j, if (marks j).1 = v then 1 else 0) +
    ∑ e : Fin T.nodes ⊕ Fin T.nodes, if e.elim T.parent Fin.succ = v then 1 else 0

/-- A native two-component source with the two-plus-one distribution of
cyclic exterior marks. The geometric order certificate concerns only
the marks, independently of the maps and their physical evaluations. -/
structure OrderedCentralSplit (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (port : Fin 3) where
  tree : MarkedDiscTree triangle J
  nodes_one : tree.nodes = 1
  edge : Fin tree.nodes
  coreOnChild : Bool
  coreMap : HolomorphicDisc triangleModel triangle J
  beadMap : HolomorphicDisc triangleModel triangle J
  core_component : tree.component (splitVertex tree edge coreOnChild) = .disc coreMap
  bead_component : tree.component (splitVertex tree edge (!coreOnChild)) = .disc beadMap
  exterior : Fin 3 → TreeMark tree
  output_mark : exterior 0 = ⟨tree.markedVertex, tree.mark⟩
  exterior_vertex : ∀ i, (exterior i).1 =
    if i = port then splitVertex tree edge (!coreOnChild) else splitVertex tree edge coreOnChild
  coreMarks : Fin 3 ↪ discBoundary
  core_order : Core.OrderedMarks coreMarks
  core_node : ((coreMarks port : ℂ) : OnePoint ℂ) = splitNode tree edge coreOnChild
  core_exterior : ∀ i, i ≠ port →
    ((coreMarks i : ℂ) : OnePoint ℂ) = ((exterior i).2 : OnePoint ℂ)
  beadMarks : Fin 2 ↪ discBoundary
  bead_node : ((beadMarks (nodeBeadMark port) : ℂ) : OnePoint ℂ) =
    splitNode tree edge (!coreOnChild)
  bead_exterior : ((beadMarks (outerBeadMark port) : ℂ) : OnePoint ℂ) =
    ((exterior port).2 : OnePoint ℂ)
  stable : ∀ v (u : HolomorphicDisc triangleModel triangle J),
    tree.component v = .disc u → ¬ u.val.Nonconstant → 3 ≤ splitSpecialCount tree exterior v

/-- The opposite description uses the retained three-marked core and
the actual two-marked unary bead, incident along a length-zero arm. -/
structure ZeroArmIncidence (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (port : Fin 3) where
  core : Core J
  bead : Bead J
  attach : core.eval port = bead.eval (nodeBeadMark port)

namespace ZeroArmIncidence

variable {port : Fin 3} (a : ZeroArmIncidence J port)

@[expose] def exteriorEval (i : Fin 3) : TrineLevel :=
  if i = port then a.bead.eval (outerBeadMark port) else a.core.eval i

@[expose] def relClass : Λ := a.core.relClass + a.bead.relClass

theorem output_zero_flow (a : ZeroArmIncidence J 0) (d : ProjectiveDiffeomorph) :
    (cupInputField_adapted d).flow 0 (a.bead.eval 1) = a.core.eval 0 := by
  simpa only [Flow.map_zero_apply, nodeBeadMark, ite_true] using a.attach.symm

theorem input_zero_flow (a : ZeroArmIncidence J port) (hp : port ≠ 0) (d : ProjectiveDiffeomorph) :
    (cupInputField_adapted d).flow 0 (a.core.eval port) = a.bead.eval 0 := by
  simpa only [Flow.map_zero_apply, nodeBeadMark, ite_eq_right hp] using a.attach

end ZeroArmIncidence

namespace OrderedCentralSplit

variable {port : Fin 3} (s : OrderedCentralSplit J port)

@[expose] def coreVertex : Fin (s.tree.nodes + 1) := splitVertex s.tree s.edge s.coreOnChild
@[expose] def beadVertex : Fin (s.tree.nodes + 1) := splitVertex s.tree s.edge (!s.coreOnChild)

theorem vertices_ne : s.coreVertex ≠ s.beadVertex := by
  have hlt := (s.tree.parent_lt s.edge).ne
  cases h : s.coreOnChild
  · simpa [coreVertex, beadVertex, splitVertex, splitFlag, h] using hlt
  · simpa [coreVertex, beadVertex, splitVertex, splitFlag, h] using hlt.symm

theorem eq_coreVertex_or_beadVertex (v : Fin (s.tree.nodes + 1)) :
    v = s.coreVertex ∨ v = s.beadVertex := by
  by_contra! h
  have hne₁ : v.val ≠ s.coreVertex.val := fun hv ↦ h.1 (Fin.ext hv)
  have hne₂ : v.val ≠ s.beadVertex.val := fun hv ↦ h.2 (Fin.ext hv)
  have hne₃ : s.coreVertex.val ≠ s.beadVertex.val := fun hv ↦ s.vertices_ne (Fin.ext hv)
  have hb := v.isLt
  have hc := s.coreVertex.isLt
  have hd := s.beadVertex.isLt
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
  rcases s.eq_coreVertex_or_beadVertex v with rfl | rfl <;>
    cases h : s.coreOnChild <;> simp [coreVertex, beadVertex, splitVertex, splitFlag, h, hn, hn.symm]

theorem bead_specialCount : splitSpecialCount s.tree s.exterior s.beadVertex = 2 := by
  unfold splitSpecialCount
  rw [s.oneIncidentFlag]
  have h : (∑ i : Fin 3, if (s.exterior i).1 = s.beadVertex then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single port]
    · simp [s.exterior_vertex, beadVertex]
    · intro i _ hi
      rw [s.exterior_vertex, ite_eq_right hi]
      exact ite_eq_right s.vertices_ne
    · simp
  rw [h]

/-- The peeled component has just two actual special points and hence
cannot be a constant disc in this stable source. -/
theorem bead_nonconstant : s.beadMap.val.Nonconstant := by
  by_contra hn
  have h := s.stable s.beadVertex s.beadMap s.bead_component hn
  rw [s.bead_specialCount] at h
  omega

@[expose] def coreMarked : MarkedDisc (L := triangle) J 3 s.coreMap.val.relClass :=
  ⟨s.coreMap, rfl, s.coreMarks⟩

@[expose] def beadMarked : MarkedDisc (L := triangle) J 2 s.beadMap.val.relClass :=
  ⟨s.beadMap, rfl, s.beadMarks⟩

@[expose] def core : Core J := Core.ofMarked s.coreMarked s.core_order

@[expose] def bead (hJ : trineProductForm.Tames J) : Bead J :=
  ⟨s.beadMap.val.relClass, Quotient.mk _ s.beadMarked, by
    intro hz
    exact ((triangleDisc_maslov_nonneg_and_zero_iff_constant hJ s.beadMap).2.mp
      (by rw [hz, map_zero])) s.bead_nonconstant⟩

theorem core_eval (i : Fin 3) : s.core.eval i = s.coreMap.val.eval (s.coreMarks i) := rfl

theorem bead_eval (hJ : trineProductForm.Tames J) (i : Fin 2) :
    (s.bead hJ).eval i = s.beadMap.val.eval (s.beadMarks i) := by
  unfold Bead.eval bead
  rfl

private theorem splitNode_eval :
    (s.tree.component s.coreVertex).toFun (splitNode s.tree s.edge s.coreOnChild) =
      (s.tree.component s.beadVertex).toFun (splitNode s.tree s.edge (!s.coreOnChild)) := by
  cases h : s.coreOnChild
  · simpa [coreVertex, beadVertex, splitVertex, splitNode, splitFlag, h] using s.tree.node_eq s.edge
  · simpa [coreVertex, beadVertex, splitVertex, splitNode, splitFlag, h] using (s.tree.node_eq s.edge).symm

theorem attach (hJ : trineProductForm.Tames J) :
    s.core.eval port = (s.bead hJ).eval (nodeBeadMark port) := by
  apply Subtype.ext
  rw [s.core_eval, s.bead_eval]
  have h := s.splitNode_eval
  rw [← s.core_node, ← s.bead_node] at h
  rw [show s.tree.component s.coreVertex = .disc s.coreMap from s.core_component,
    show s.tree.component s.beadVertex = .disc s.beadMap from s.bead_component] at h
  exact h

/-- The actual node becomes the zero-time matching in the ordinary
binary arm, with the same two ordered marked map orbits. -/
@[expose] def toZeroArm (hJ : trineProductForm.Tames J) : ZeroArmIncidence J port :=
  ⟨s.core, s.bead hJ, s.attach hJ⟩

theorem exteriorEval_toZeroArm (hJ : trineProductForm.Tames J) (i : Fin 3) :
    (s.toZeroArm hJ).exteriorEval i = (s.exterior i).eval := by
  apply Subtype.ext
  let p : OnePoint ℂ := (s.exterior i).2
  change ((s.toZeroArm hJ).exteriorEval i : TrineProduct) =
    (s.tree.component (s.exterior i).1).toFun p
  by_cases hi : i = port
  · subst i
    rw [ZeroArmIncidence.exteriorEval, ite_eq_left rfl]
    change ((s.bead hJ).eval (outerBeadMark port) : TrineProduct) = _
    rw [s.bead_eval]
    have hv : (s.exterior port).1 = s.beadVertex := by
      simp [s.exterior_vertex, beadVertex]
    rw [hv, show s.tree.component s.beadVertex = .disc s.beadMap from s.bead_component]
    change s.beadMap.val (s.beadMarks (outerBeadMark port)) = (StableDiscComponent.disc s.beadMap).toFun p
    rw [← show ((s.beadMarks (outerBeadMark port) : ℂ) : OnePoint ℂ) = p from s.bead_exterior]
    rfl
  · rw [ZeroArmIncidence.exteriorEval, ite_eq_right hi]
    change (s.core.eval i : TrineProduct) = _
    rw [s.core_eval]
    have hv : (s.exterior i).1 = s.coreVertex := by
      simp [s.exterior_vertex, hi, coreVertex]
    rw [hv, show s.tree.component s.coreVertex = .disc s.coreMap from s.core_component]
    change s.coreMap.val (s.coreMarks i) = (StableDiscComponent.disc s.coreMap).toFun p
    rw [← show ((s.coreMarks i : ℂ) : OnePoint ℂ) = p from s.core_exterior i hi]
    rfl

theorem relClass_toZeroArm (hJ : trineProductForm.Tames J) :
    (s.toZeroArm hJ).relClass = s.tree.relClass := by
  have hv : (Finset.univ : Finset (Fin (s.tree.nodes + 1))) = {s.coreVertex, s.beadVertex} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact s.eq_coreVertex_or_beadVertex v
  unfold MarkedDiscTree.relClass
  rw [hv, Finset.sum_insert (by simpa only [Finset.mem_singleton] using s.vertices_ne),
    Finset.sum_singleton]
  rw [show s.tree.component s.coreVertex = .disc s.coreMap from s.core_component,
    show s.tree.component s.beadVertex = .disc s.beadMap from s.bead_component]
  rfl

/-- A constant retained ghost contributes the identical physical
attachment and zero integral class. The other component still carries
the full nonzero bead class. -/
theorem ghost_readback (hJ : trineProductForm.Tames J) (hconst : ¬ s.coreMap.val.Nonconstant) :
    s.core.relClass = 0 ∧ s.tree.relClass = (s.bead hJ).relClass ∧
      ∀ i, s.core.eval i = (s.bead hJ).eval (nodeBeadMark port) := by
  have hz : s.core.relClass = 0 := V4.disc_relClass_eq_zero_of_not_nonconstant _ hconst
  refine ⟨hz, ?_, fun i ↦ (s.core.eval_eq_eval_of_class_zero hJ hz i port).trans (s.attach hJ)⟩
  rw [← s.relClass_toZeroArm hJ]
  change s.core.relClass + (s.bead hJ).relClass = (s.bead hJ).relClass
  rw [hz, zero_add]

end OrderedCentralSplit

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
