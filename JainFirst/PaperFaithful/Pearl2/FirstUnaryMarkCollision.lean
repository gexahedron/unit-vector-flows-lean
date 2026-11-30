module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
public import JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier
import all JainFirst.Floer.StableDiscs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-!
# The two-marked trine collision target

When the two exterior marks meet, the target has a constant root with
both marks and one nodal flag. Its leaf is the actual one-marked positive
disc. The two orders of the root flags encode the two nullary insertions
in the same-field binary configuration at the minimum.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped BigOperators Classical ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryBoundaryTree (EdgeFlag edgeVertex)
open FirstUnaryStableTree (Component NativeTree)
open FirstUnaryCarrier (unstableSet_minimum)
open MorseCarriers TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

/-- The original native component and node data with the other ordered
boundary mark restored. Stability counts both marks and all nodes. -/
structure TwoMarkedStableDisc where
  tree : NativeTree
  secondVertex : Fin (tree.nodes + 1)
  secondMark : (tree.component secondVertex).boundary
  second_distinct_flags : ∀ e : EdgeFlag tree.nodes,
    edgeVertex tree.parent e = secondVertex → (tree.flag e : OnePoint ℂ) ≠ secondMark
  marks_distinct : tree.markedVertex = secondVertex → (tree.mark : OnePoint ℂ) ≠ secondMark
  stable : ∀ v, (∃ x, ∀ z ∈ (tree.component v).source, (tree.component v).toFun z = x) →
    3 ≤ (if v = tree.markedVertex then 1 else 0) + (if v = secondVertex then 1 else 0) +
      ∑ e : EdgeFlag tree.nodes,
        if edgeVertex tree.parent e = v then
          if (tree.component v).boundary.Nonempty ∧
            (tree.flag e : OnePoint ℂ) ∉ (tree.component v).boundary then 2 else 1
        else 0

/-- The second evaluation is the actual boundary evaluation of its component. -/
@[expose] def TwoMarkedStableDisc.evalSecond (v : TwoMarkedStableDisc) : TrineLevel :=
  ⟨(v.tree.component v.secondVertex).toFun v.secondMark,
    (v.tree.component v.secondVertex).eval_mem v.secondMark.property⟩

/-- The degree-zero Y-configuration whose half-rays are all in the same
field as the unbroken unary configurations. -/
structure MinimumY where
  node : TrineLevel
  output : BackwardEdge trineShearMorseField node p₀
  input : Fin 2 → ForwardEdge trineShearMorseField node p₀

theorem MinimumY.node_eq_minimum (y : MinimumY) : y.node = p₀ := by
  have h := Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineShearMorseField_adapted
    isPreconnected_Iic y.output (Iic_mem_atBot 0))
  rw [unstableSet_minimum, mem_singleton_iff] at h
  exact h

instance : Subsingleton MinimumY where
  allEq y y' := by
    have he := y.node_eq_minimum.trans y'.node_eq_minimum.symm
    obtain ⟨p, a, g⟩ := y
    obtain ⟨q, b, h⟩ := y'
    change p = q at he
    subst q
    rw [HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Iic a b]
    rw [show g = h from funext fun j ↦ HalfTrajectory.eq_of_same_node
      trineShearMorseField_adapted isPreconnected_Ici (g j) (h j)]

private theorem flow_minimum (t : ℝ) : Φ t p₀ = p₀ :=
  trineShearMorseField_adapted.flow_apply_of_mfderiv_eq_zero
    (trineShearMorsePoint_critical 0) t

private theorem minimum_flow_tendsto (F : Filter ℝ) : Tendsto (fun t : ℝ ↦ Φ t p₀) F (𝓝 p₀) :=
  tendsto_const_nhds.congr (fun t ↦ (flow_minimum t).symm)

def MinimumY.minimum : MinimumY where
  node := p₀
  output := HalfTrajectory.ofFlow trineShearMorseField_adapted (Iic_mem_atBot 0) (minimum_flow_tendsto _)
  input _ := HalfTrajectory.ofFlow trineShearMorseField_adapted (Ici_mem_atTop 0) (minimum_flow_tendsto _)

@[expose] def MinimumY.centerDisc (y : MinimumY) : TrineDisc := by
  refine ⟨⟨fun _ ↦ y.node.val, contMDiffOn_const, fun _ _ ↦ y.node.property⟩, ?_⟩
  intro w hw
  change mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ y.node.val) w Complex.I =
    triangleProductStructure y.node.val
      (mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ y.node.val) w (1 : ℂ))
  simp

theorem MinimumY.centerDisc_relClass (y : MinimumY) : y.centerDisc.val.relClass = 0 := by
  apply Floer.V4.disc_relClass_eq_zero_of_not_nonconstant
  rintro ⟨_, _, h⟩
  exact h rfl

theorem MinimumY.centerDisc_eval (y : MinimumY) (w : discBoundary) :
    y.centerDisc.val.eval w = y.node := rfl

instance : Unique MinimumY where
  default := MinimumY.minimum
  uniq _ := Subsingleton.elim _ _

private def negOne : discBoundary := ⟨-1, by simp [discBoundary]⟩
private def posI : discBoundary := ⟨Complex.I, by simp [discBoundary]⟩
private def negI : discBoundary := ⟨-Complex.I, by simp [discBoundary]⟩

/-- Zero-based nullary insertion slot in the cyclically ordered root. -/
@[expose] def nodeSlot (upper : Bool) : Fin 2 := if upper then 1 else 0

private def rootMark (upper : Bool) : Fin 3 → discBoundary :=
  if upper then ![negOne, negI, triangleFirstMark] else ![negOne, triangleFirstMark, posI]

private theorem rootMark_injective (upper : Bool) : Injective (rootMark upper) := by
  intro a b h
  have hr := congrArg (fun z : discBoundary ↦ (z : ℂ).re) h
  have hi := congrArg (fun z : discBoundary ↦ (z : ℂ).im) h
  have hc := And.intro hr hi
  cases upper <;> fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | norm_num [rootMark, negOne, negI, posI, FirstUnaryMorseBoundary.firstMark_value] at hc

private def discBoundaryAt (d : TrineDisc) (z : discBoundary) :
    (StableDiscComponent.disc d).boundary := ⟨(z.val : OnePoint ℂ), z.val, z.property, rfl⟩

private def discSourceAt (d : TrineDisc) (z : discBoundary) :
    (StableDiscComponent.disc d).source :=
  ⟨(z.val : OnePoint ℂ), z.val, Metric.sphere_subset_closedBall z.property, rfl⟩

private abbrev rootDisc : TrineDisc := MinimumY.minimum.centerDisc
private abbrev leafDisc (i : Fin 3) : TrineDisc := (normalizedRaw i).disc.map

private def component (i : Fin 3) : Fin 2 → Component :=
  ![.disc rootDisc, .disc (leafDisc i)]

private def collisionFlag (i : Fin 3) (upper : Bool) (e : EdgeFlag 1) :
    (component i (edgeVertex (fun _ ↦ 0) e)).source := by
  cases e with
  | inl j => exact discSourceAt _ (rootMark upper (nodeSlot upper).succ)
  | inr j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact discSourceAt (leafDisc i) triangleFirstMark

private theorem node_eval_leaf (i : Fin 3) : (leafDisc i).val.eval triangleFirstMark = p₀ := by
  rw [show triangleFirstMark = (normalizedRaw i).disc.mark 0 from (normalizedRaw_mark i).symm]
  exact (normalizedRaw i).eval_first.trans trineShearMorsePoint_zero.symm

private def nativeTree (i : Fin 3) (upper : Bool) : NativeTree where
  nodes := 1
  component := component i
  parent := fun _ ↦ 0
  parent_lt := fun _ ↦ Fin.succ_pos _
  flag := collisionFlag i upper
  distinct := by
    intro e f he _
    rcases e with a | a <;> rcases f with b | b
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact (Fin.succ_ne_zero _ he.symm).elim
    · exact (Fin.succ_ne_zero _ he).elim
    · exact congrArg Sum.inr (Subsingleton.elim a b)
  boundary_iff := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact iff_of_true (discBoundaryAt _ (rootMark upper (nodeSlot upper).succ)).property
      (discBoundaryAt _ triangleFirstMark).property
  disc_attaches_at_boundary := by
    intro j _
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (discBoundaryAt _ triangleFirstMark).property
  sphere_attaches_at_infty := by
    intro j h
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (Set.nonempty_iff_ne_empty.1
      ⟨(discBoundaryAt (leafDisc i) triangleFirstMark).val,
        (discBoundaryAt (leafDisc i) triangleFirstMark).property⟩ h).elim
  node_eq := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (congrArg Subtype.val (node_eval_leaf i)).symm
  root_disc := ⟨_, (discBoundaryAt rootDisc (rootMark upper 0)).property⟩
  markedVertex := 0
  mark := discBoundaryAt _ (rootMark upper 0)
  mark_distinct := by
    intro e he
    cases e with
    | inl j =>
      intro h
      have heq := rootMark_injective upper (Subtype.ext (OnePoint.coe_injective h))
      exact Fin.succ_ne_zero _ heq
    | inr j => exact (Fin.succ_ne_zero _ he).elim

private theorem leaf_nonconstant (i : Fin 3) : (leafDisc i).val.Nonconstant := by
  by_contra hn
  have hz := Floer.V4.disc_relClass_eq_zero_of_not_nonconstant (leafDisc i).val hn
  have h := congrArg trineRelativeMaslov ((normalizedRaw_class i).symm.trans hz)
  rw [trineRelativeMaslov_diagonalBasis] at h
  exact (by norm_num : (2 : ℤ) ≠ 0) (h.trans (map_zero _))

/-- The actual two-component stable target. The root's two external marks
and its one boundary node contribute exactly three special points. -/
def target (i : Fin 3) (upper : Bool) : TwoMarkedStableDisc where
  tree := nativeTree i upper
  secondVertex := 0
  secondMark := discBoundaryAt _ (rootMark upper (nodeSlot upper).rev.succ)
  second_distinct_flags := by
    intro e he
    cases e with
    | inl j =>
      intro h
      have hh := rootMark_injective upper (Subtype.ext (OnePoint.coe_injective h))
      have hc := Fin.succ_injective _ hh
      cases upper <;> exact (by decide : ¬ _ = _) hc
    | inr j => exact (Fin.succ_ne_zero _ he).elim
  marks_distinct := by
    intro _ h
    have hh := rootMark_injective upper (Subtype.ext (OnePoint.coe_injective h))
    exact Fin.succ_ne_zero _ hh.symm
  stable := by
    intro v h
    fin_cases v
    · change 3 ≤ (1 + 1) + ∑ e : EdgeFlag 1,
        if edgeVertex (fun _ ↦ 0) e = (0 : Fin 2) then
          if (component i 0).boundary.Nonempty ∧
            (collisionFlag i upper e : OnePoint ℂ) ∉ (component i 0).boundary then 2 else 1
        else 0
      have hflag : (collisionFlag i upper (.inl (0 : Fin 1)) : OnePoint ℂ) ∈
          (component i 0).boundary :=
        (discBoundaryAt _ (rootMark upper (nodeSlot upper).succ)).property
      have hleft : edgeVertex (fun _ ↦ 0) (.inl (0 : Fin 1)) = (0 : Fin 2) := rfl
      have hright : edgeVertex (fun _ ↦ 0) (.inr (0 : Fin 1)) ≠ (0 : Fin 2) := by
        change (1 : Fin 2) ≠ 0
        decide
      have hbound : ¬ ((component i 0).boundary.Nonempty ∧
          (collisionFlag i upper (.inl (0 : Fin 1)) : OnePoint ℂ) ∉ (component i 0).boundary) :=
        fun h ↦ h.2 hflag
      rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [ite_eq_left hleft, ite_eq_right hright, ite_eq_right hbound]
      decide
    · obtain ⟨x, hx⟩ := h
      obtain ⟨a, b, hab⟩ := leaf_nonconstant i
      exact (hab ((hx (a.val : OnePoint ℂ) ⟨a.val, a.property, rfl⟩).trans
        (hx (b.val : OnePoint ℂ) ⟨b.val, b.property, rfl⟩).symm)).elim

theorem target_relClass (i : Fin 3) (upper : Bool) :
    (target i upper).tree.relClass = trineDiagonalBasis i := by
  rw [MarkedDiscTree.relClass]
  change (∑ v : Fin 2, (component i v).relClass) = _
  rw [Fin.sum_univ_two]
  change rootDisc.val.relClass + (leafDisc i).val.relClass = _
  rw [MinimumY.centerDisc_relClass, zero_add, normalizedRaw_class]

theorem target_energy_eq (i : Fin 3) (upper : Bool) :
    (target i upper).tree.energy trineProductForm = trineRelativeArea (trineDiagonalBasis i) := by
  rw [FirstUnaryStableTree.energy_eq_relativeArea, target_relClass]

theorem target_eval_minimum (i : Fin 3) (upper : Bool) :
    (target i upper).tree.eval = p₀ ∧ (target i upper).evalSecond = p₀ :=
  ⟨rfl, rfl⟩

theorem target_components (i : Fin 3) (upper : Bool) :
    (target i upper).tree.component 0 = .disc MinimumY.minimum.centerDisc ∧
      (target i upper).tree.component 1 = .disc (normalizedRaw i).disc.map := by
  unfold target nativeTree component
  exact ⟨rfl, rfl⟩

theorem target_nodes (i : Fin 3) (upper : Bool) : (target i upper).tree.nodes = 1 := by
  unfold target nativeTree
  rfl

/-- Both actual rays limiting to the trivalent root belong to the very same
Morse model as the unbroken family. The marked leaf attaches at that node. -/
theorem target_ray_data (i : Fin 3) (upper : Bool) :
    (target i upper).tree.eval = MinimumY.minimum.node ∧
      (target i upper).evalSecond = MinimumY.minimum.node ∧
      (normalizedRaw i).disc.map.val.eval ((normalizedRaw i).disc.mark 0) = MinimumY.minimum.node := by
  refine ⟨(target_eval_minimum i upper).1, (target_eval_minimum i upper).2, ?_⟩
  exact (normalizedRaw i).eval_first.trans trineShearMorsePoint_zero.symm

theorem collision_forward_ray_tendsto (i : Fin 3) (upper : Bool)
    (w : ℕ → FirstUnaryMorseBoundary.MinimumPhase)
    (h : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) (t : Ici (0 : ℝ)) :
    Tendsto (fun n ↦ (FirstUnaryMorseBoundary.fromPhase i (w n)).input.curve t) atTop
      (𝓝 ((MinimumY.minimum.input (nodeSlot upper).rev).curve t)) := by
  have hax := (FirstUnaryMorseBoundary.continuous_axialBoundary i).continuousAt.tendsto.comp h
  have hs : Incidence.axialBoundary i (1 : Circle) = p₀ :=
    (Incidence.axialBoundary_one i).trans trineShearMorsePoint_zero.symm
  rw [hs] at hax
  simp only [FirstUnaryMorseBoundary.fromPhase_input_curve]
  change Tendsto (fun n ↦ Φ t.val (Incidence.axialBoundary i (w n).val)) atTop (𝓝 (Φ t.val p₀))
  exact ((Φ).continuous_toFun t.val).continuousAt.tendsto.comp hax

theorem collision_backward_ray_eq (i : Fin 3) (w : FirstUnaryMorseBoundary.MinimumPhase) :
    (FirstUnaryMorseBoundary.fromPhase i w).output.curve = MinimumY.minimum.output.curve :=
  FirstUnaryCarrier.Raw.ray_curve_eq_of_node_eq
    ((FirstUnaryMorseBoundary.phaseDisc_eval_zero i w.val w.property.1).trans
      trineShearMorsePoint_zero.symm) isPreconnected_Iic
    (FirstUnaryMorseBoundary.fromPhase i w).output MinimumY.minimum.output

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
