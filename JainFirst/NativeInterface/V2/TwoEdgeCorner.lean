module

public import JainFirst.NativeInterface.V2.TwoTrianglePlumbing
public import JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V4.Coherence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# A five-marked corner with a child triangle at each root input

The two Cayley blocks are `a, a + s (b - a)` and `b - t (b - a), b`.
The root first input carries the left child and its second input carries the
right child. The two merged root domains are the existing four-marked families.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ComplexConjugate ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.TwoEdgeCorner

open Floer

set_option backward.isDefEq.respectTransparency false

private abbrev firstAngle : ℝ := 2 * Real.pi / 3
private abbrev lastAngle : ℝ := 4 * Real.pi / 3

/-- Ordered labels on the pentagon after splicing both child triangles. -/
def parentLabels {O : Type} (X Y Z : Fin 3 → O) : Fin 5 → O := ![X 0, Y 1, X 1, Z 1, X 2]

/-- The two ordered children attach to the two different root inputs. -/
@[expose] def tree {O : Type} (X Y Z : Fin 3 → O) : DomainTree O where
  edges := 2
  arity := fun _ ↦ 2
  domain := fun _ ↦ normalizedTriangle
  labels := ![X, Y, Z]
  parent := fun _ ↦ 0
  slot := id

theorem tree_valid {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2) :
    (tree X Y Z).Valid := by
  refine ⟨fun _ ↦ le_rfl, fun e ↦ Fin.succ_pos (n := 2) e, ?_, ?_⟩
  · intro e f _ h
    exact Fin.ext h
  · intro e
    fin_cases e
    · exact ⟨hYL, hYR⟩
    · exact ⟨hZL, hZR⟩

private def movingRight (t : ℝ) : ℝ := b - t * separation

private theorem marks_ordered {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : s < 1 / 4) (ht' : t < 1 / 4) :
    a < movingMark s ∧ movingMark s < movingRight t ∧ movingRight t < b := by
  have hsΔ := mul_pos hs separation_pos
  have htΔ := mul_pos ht separation_pos
  have hst := mul_lt_mul_of_pos_right (show s + t < 1 by linarith) separation_pos
  unfold movingMark movingRight
  constructor
  · linarith
  · constructor
    · rw [add_mul, one_mul] at hst
      have hd : separation = b - a := rfl
      linarith
    · linarith

private theorem pentagon_order_angles {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hs' : s < 1 / 4) (ht' : t < 1 / 4) :
    firstAngle < boundaryCayleyAngle (movingMark s) ∧
      boundaryCayleyAngle (movingMark s) < boundaryCayleyAngle (movingRight t) ∧
      boundaryCayleyAngle (movingRight t) < lastAngle := by
  have h := marks_ordered hs ht hs' ht'
  have hleft := strictMono_boundaryCayleyAngle h.1
  have hright := strictMono_boundaryCayleyAngle h.2.2
  rw [boundaryCayleyAngle_a] at hleft
  rw [boundaryCayleyAngle_b] at hright
  exact ⟨hleft, strictMono_boundaryCayleyAngle h.2.1, hright⟩

private def pentagon (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1 / 4) (ht' : t < 1 / 4) : Domain 4 where
  angle := ![0, firstAngle, boundaryCayleyAngle (movingMark s), boundaryCayleyAngle (movingRight t), lastAngle]
  angle_nonneg := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact α_mem.1.le
    · exact (boundaryCayleyAngle_mem _).1.le
    · exact (boundaryCayleyAngle_mem _).1.le
    · exact β_mem.1.le
  angle_lt := by
    intro i
    fin_cases i
    · exact Real.two_pi_pos
    · exact α_mem.2
    · exact (boundaryCayleyAngle_mem _).2
    · exact (boundaryCayleyAngle_mem _).2
    · exact β_mem.2
  ordered := by
    obtain ⟨hleft, hmiddle, hright⟩ := pentagon_order_angles hs ht hs' ht'
    have hleft_pos : 0 < 2 * Real.pi / 3 := α_mem.1
    have hright_pos : 0 < 4 * Real.pi / 3 := β_mem.1
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [firstAngle, lastAngle] <;> linarith [Real.pi_pos]

private theorem pentagon_normalized (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1 / 4) (ht' : t < 1 / 4) :
    pentagon s t hs ht hs' ht' ∈ NormalizedDomain 4 := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  have he : i = 1 := Fin.ext hi
  subst i
  rfl

/-- The two actual coordinates and no component moduli for three triangles. -/
def parameter (r u : ℝ) : SewingParameters 2 0 := (![r, u], fun i ↦ Fin.elim0 i)

private def scale (p : SewingParameters 2 0) (e : Fin 2) : ℝ := oneNodeScale (p.1 e)

private theorem scale_pos {p : SewingParameters 2 0} (hp : SewingPositive p) (e : Fin 2) : 0 < scale p e :=
  oneNodeScale_pos (hp e)

private theorem scale_lt (p : SewingParameters 2 0) (e : Fin 2) : scale p e < 1 / 4 := oneNodeScale_lt _

/-- The actual positive parent. The type `Domain 4` requires a total value
also outside the positive parameters, where the nodal component data are used. -/
def parentDomain (p : SewingParameters 2 0) : Domain 4 := by
  classical
  exact if hp : SewingPositive p then
    pentagon (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt p 0) (scale_lt p 1)
  else pentagon (1 / 8) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem parentDomain_positive {p : SewingParameters 2 0} (hp : SewingPositive p) :
    parentDomain p = pentagon (scale p 0) (scale p 1) (scale_pos hp 0) (scale_pos hp 1) (scale_lt p 0) (scale_lt p 1) := by
  unfold parentDomain
  rw [dite_eq_left hp]

theorem parentDomain_normalized (p : SewingParameters 2 0) : parentDomain p ∈ NormalizedDomain 4 := by
  unfold parentDomain
  split <;> exact pentagon_normalized _ _ _ _ _ _

private theorem boundaryCayleyAngle_neg (x : ℝ) : boundaryCayleyAngle (-x) = 2 * Real.pi - boundaryCayleyAngle x := by
  unfold boundaryCayleyAngle
  rw [Real.arctan_neg]
  ring

private theorem b_eq_neg_a : b = -a := by
  have h : boundaryCayleyAngle (-a) = boundaryCayleyAngle b := by
    rw [boundaryCayleyAngle_neg, boundaryCayleyAngle_a, boundaryCayleyAngle_b]
    change 2 * Real.pi - 2 * Real.pi / 3 = 4 * Real.pi / 3
    ring
  exact (strictMono_boundaryCayleyAngle.injective h).symm

private theorem movingRight_eq_neg_movingMark (t : ℝ) : movingRight t = -movingMark t := by
  unfold movingRight movingMark
  rw [b_eq_neg_a]
  ring

private theorem rightNode_pentagonAngle (t : ℝ) :
    boundaryCayleyAngle (movingRight t) = 2 * Real.pi - boundaryCayleyAngle (movingMark t) := by
  rw [movingRight_eq_neg_movingMark, boundaryCayleyAngle_neg]

private theorem firstParameter_pos {r : ℝ} (hr : 0 < r) : SewingPositive (oneNodeParameter r) := fun _ ↦ hr

/-- The root's merged representative obtained by sewing the left edge. -/
def leftMergedDomain (r : ℝ) : Domain 3 := oneNodeParentDomain (oneNodeParameter r)

/-- The root's merged representative obtained by sewing the right edge. -/
def rightMergedDomain (u : ℝ) : Domain 3 := oneNodeSecondParentDomain (oneNodeParameter u)

/-- At `s = 0` the left moving mark joins its neighbour and the fixed finite
marks are those of the actual right-endpoint quadrilateral. -/
private theorem rightMergedDomain_movingAngle (u : ℝ) (hu : 0 < u) :
    (rightMergedDomain u).angle 2 = boundaryCayleyAngle (movingRight (oneNodeScale u)) := by
  have h := oneNodeParentDomain_pos (oneNodeParameter u) (firstParameter_pos hu)
  change 2 * Real.pi - (oneNodeParentDomain (oneNodeParameter u)).angle 2 = _
  rw [h, rightNode_pentagonAngle]
  rfl

/-- At `t = 0` the right moving mark joins its neighbour and the fixed finite
marks are those of the actual left-endpoint quadrilateral. -/
private theorem leftMergedDomain_movingAngle (r : ℝ) (hr : 0 < r) :
    (leftMergedDomain r).angle 2 = boundaryCayleyAngle (movingMark (oneNodeScale r)) := by
  rw [leftMergedDomain, oneNodeParentDomain_pos (oneNodeParameter r) (firstParameter_pos hr)]
  rfl

/-- The actual one-edge partial corner, contracting precisely the supplied
nonzero gluing coordinate. The supplied merged domain is the corresponding
existing four-marked smoothing. -/
@[expose] def partialTree {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : DomainTree O :=
  DomainTree.contractEdge hT sewn (Fin.cases (leftMergedDomain t) (fun _ ↦ rightMergedDomain t) sewn)

private theorem retainedEdge_eq_rev {O : Type} (X Y Z : Fin 3 → O) (sewn : Fin 2) :
    ((DomainTree.retainedEdges (T := tree X Y Z) sewn) (0 : Fin 1)).val = sewn.rev := by
  apply Fin.ext
  simp only [DomainTree.retainedEdges, DomainTree.omitEquiv_val]
  fin_cases sewn <;> rfl

private theorem retainedVertex_root {O : Type} (X Y Z : Fin 3 → O) (sewn : Fin 2) :
    ((DomainTree.retainedVertices (T := tree X Y Z) sewn) (0 : Fin 2)).val = 0 :=
  DomainTree.retainedVertices_zero (T := tree X Y Z) sewn

private theorem retainedVertex_child {O : Type} (X Y Z : Fin 3 → O) (sewn : Fin 2) :
    ((DomainTree.retainedVertices (T := tree X Y Z) sewn) (1 : Fin 2)).val = sewn.rev.succ := by
  change ((DomainTree.retainedVertices (T := tree X Y Z) sewn) (0 : Fin 1).succ).val = sewn.rev.succ
  rw [DomainTree.retainedVertices_succ, retainedEdge_eq_rev]

theorem partialTree_valid {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : (partialTree hT sewn t).Valid :=
  DomainTree.contractEdge_valid hT sewn _

theorem partialTree_edges {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : (partialTree hT sewn t).edges = 1 := rfl

theorem partialTree_parent {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : (partialTree hT sewn t).parent (0 : Fin 1) = (0 : Fin 2) := by
  change DomainTree.contractVertex hT sewn (0 : Fin 3) = (0 : Fin 2)
  exact DomainTree.contractVertex_zero hT sewn

theorem partialTree_arity_root {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : (partialTree hT sewn t).arity (0 : Fin 2) = 3 := by
  change DomainTree.contractedArity (T := tree X Y Z) sewn (0 : Fin 2) = 3
  unfold DomainTree.contractedArity
  rw [retainedVertex_root X Y Z sewn]
  change (if (0 : Fin 3) = 0 then 3 else 2) = 3
  simp

theorem partialTree_arity_child {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : (partialTree hT sewn t).arity (1 : Fin 2) = 2 := by
  change DomainTree.contractedArity (T := tree X Y Z) sewn (1 : Fin 2) = 2
  unfold DomainTree.contractedArity
  rw [retainedVertex_child X Y Z sewn]
  exact ite_eq_right (Fin.succ_ne_zero _)

/-- When the left node is sewn the right input shifts from slot one to slot two.
When the right node is sewn the left input remains slot zero. -/
theorem partialTree_retained_slot {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : ((partialTree hT sewn t).slot (0 : Fin 1)).val = if sewn = 0 then 2 else 0 := by
  change (DomainTree.contractInput hT sewn (DomainTree.retainedNodalInput hT sewn (0 : Fin 1))).2.val = _
  rw [DomainTree.contractInput_slot_parent hT sewn _ rfl]
  change EdgeContraction.spliceParentIndex sewn.val 2
    ((DomainTree.retainedEdges (T := tree X Y Z) sewn) (0 : Fin 1)).val.val = _
  rw [retainedEdge_eq_rev]
  fin_cases sewn <;> rfl

/-- The surviving edge is exactly the coordinate complementary to the sewn one. -/
theorem partialTree_retained_edge {O : Type} (X Y Z : Fin 3 → O)
    (p : SewingParameters 2 0) (sewn : Fin 2) (hpos : 0 < p.1 sewn) (hzero : ∀ e, e ≠ sewn → p.1 e = 0) :
    let e := DomainTree.retainedEdgesAtSingleSmoothing (T := tree X Y Z) sewn p hpos hzero (0 : Fin 1)
    e.val = sewn.rev := by
  exact retainedEdge_eq_rev X Y Z sewn

def mergedRootLabels {O : Type} (X Y Z : Fin 3 → O) (sewn : Fin 2) : Fin 4 → O :=
  Fin.cases (oneNodeParentLabels X Y) (fun _ ↦ oneNodeSecondParentLabels X Z) sewn

/-- The new root has the same ordered labels as its actual one-node smoothing. -/
theorem partialTree_root_labels {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) (j : Fin 4) :
    (partialTree hT sewn t).labels (0 : Fin 2)
      (Fin.cast (congrArg (· + 1) (partialTree_arity_root hT sewn t).symm) j) = mergedRootLabels X Y Z sewn j := by
  let w : Domain 3 := Fin.cases (leftMergedDomain t) (fun _ ↦ rightMergedDomain t) sewn
  let i := Fin.cast (congrArg (· + 1) (partialTree_arity_root hT sewn t).symm) j
  have hv : ((DomainTree.retainedVertices (T := tree X Y Z) sewn) (0 : Fin 2)).val = (tree X Y Z).parent sewn :=
    retainedVertex_root X Y Z sewn
  have H := DomainTree.contractEdge_label_at_mergedIndex hT sewn w hv (i := i) (j := j) rfl
  refine H.trans ?_
  fin_cases sewn
  · exact congrFun (EdgeContraction.spliceLabels_twoTriangles X Y) j
  · fin_cases j <;> rfl

private theorem mpr_heq {α β : Sort _} (h : α = β) (x : β) : HEq (h.mpr x) x := by
  cases h
  rfl

/-- At a partial corner the only root domain is the pre-existing normalized
one-node smoothing for the sewn edge. -/
theorem partialTree_root_domain {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) :
    HEq ((partialTree hT sewn t).domain (0 : Fin 2))
      ((Fin.cases (leftMergedDomain t) (fun _ ↦ rightMergedDomain t) sewn) : Domain 3) := by
  let w : Domain 3 := Fin.cases (leftMergedDomain t) (fun _ ↦ rightMergedDomain t) sewn
  change HEq (DomainTree.contractedDomain (T := tree X Y Z) sewn w (0 : Fin 2)) w
  unfold DomainTree.contractedDomain
  split
  · apply mpr_heq
  · rename_i h
    exact (h (retainedVertex_root X Y Z sewn)).elim

private theorem pentagon_puncture_0 (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hs' : s < 1 / 4) (ht' : t < 1 / 4) : (pentagon s t hs ht hs' ht').puncture 0 = 1 :=
  triangle_puncture_0
private theorem pentagon_puncture_1 (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hs' : s < 1 / 4) (ht' : t < 1 / 4) : (pentagon s t hs ht hs' ht').puncture 1 = realCayley a :=
  triangle_puncture_1
private theorem pentagon_puncture_2 (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hs' : s < 1 / 4) (ht' : t < 1 / 4) : (pentagon s t hs ht hs' ht').puncture 2 = realCayley (movingMark s) :=
  phase_boundaryCayleyAngle _
private theorem pentagon_puncture_3 (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hs' : s < 1 / 4) (ht' : t < 1 / 4) : (pentagon s t hs ht hs' ht').puncture 3 = realCayley (movingRight t) :=
  phase_boundaryCayleyAngle _
private theorem pentagon_puncture_4 (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hs' : s < 1 / 4) (ht' : t < 1 / 4) : (pentagon s t hs ht hs' ht').puncture 4 = realCayley b :=
  triangle_puncture_2

private def realPentagonSide (s t : ℝ) (i : Fin 5) : Set ℝ :=
  ![Ioi b, Iio a, Ioo a (movingMark s), Ioo (movingMark s) (movingRight t), Ioo (movingRight t) b] i

private theorem pentagon_side (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hs' : s < 1 / 4) (ht' : t < 1 / 4)
    (i : Fin 5) : (pentagon s t hs ht hs' ht').side i = realCayley '' realPentagonSide s t i := by
  fin_cases i
  · exact triangle_side_0
  · exact triangle_side_1
  · change phase '' Ioo firstAngle (boundaryCayleyAngle (movingMark s)) =
      realCayley '' Ioo a (movingMark s)
    rw [phase_image_between α_mem (boundaryCayleyAngle_mem _), boundaryCayleyCoordinate_angle]
    rfl
  · change phase '' Ioo (boundaryCayleyAngle (movingMark s)) (boundaryCayleyAngle (movingRight t)) =
      realCayley '' Ioo (movingMark s) (movingRight t)
    rw [phase_image_between (boundaryCayleyAngle_mem _) (boundaryCayleyAngle_mem _),
      boundaryCayleyCoordinate_angle, boundaryCayleyCoordinate_angle]
  · change phase '' Ioo (boundaryCayleyAngle (movingRight t)) lastAngle =
      realCayley '' Ioo (movingRight t) b
    rw [phase_image_between (boundaryCayleyAngle_mem _) β_mem, boundaryCayleyCoordinate_angle]
    rfl

private theorem real_side_mem {s t x : ℝ} {hs : 0 < s} {ht : 0 < t} {hs' : s < 1 / 4} {ht' : t < 1 / 4}
    {i : Fin 5} (hx : x ∈ realPentagonSide s t i) :
    realCayley x ∈ (pentagon s t hs ht hs' ht').side i := by
  rw [pentagon_side]
  exact mem_image_of_mem _ hx

private theorem movingMark_tendsto_at {s : ℕ → ℝ} {q : ℝ} (hs : Tendsto s atTop (𝓝 q)) :
    Tendsto (fun k ↦ movingMark (s k)) atTop (𝓝 (movingMark q)) :=
  (tendsto_const_nhds (x := a)).add (hs.mul_const separation)

private theorem movingRight_tendsto_at {t : ℕ → ℝ} {q : ℝ} (ht : Tendsto t atTop (𝓝 q)) :
    Tendsto (fun k ↦ movingRight (t k)) atTop (𝓝 (movingRight q)) :=
  (tendsto_const_nhds (x := b)).sub (ht.mul_const separation)

private theorem movingRight_tendsto {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun k ↦ movingRight (t k)) atTop (𝓝 b) := by
  simpa only [movingRight, zero_mul, sub_zero] using movingRight_tendsto_at ht

private def rootCluster : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

private theorem rootCluster_surjective : Surjective rootCluster := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨4, rfl⟩

private theorem root_componentLimit {O : Type} (X Y Z : Fin 3 → O) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (hs' : ∀ k, s k < 1 / 4) (ht' : ∀ k, t k < 1 / 4)
    (hzeroS : Tendsto s atTop (𝓝 0)) (hzeroT : Tendsto t atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) X
      (fun k ↦ pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)) normalizedTriangle
      (fun _ ↦ DiscAutomorphism.refl) rootCluster := by
  let d (k : ℕ) := pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)
  refine ⟨rootCluster_surjective, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · change Tendsto (fun k ↦ (d k).puncture 0) atTop (𝓝 (normalizedTriangle.puncture 0))
      simpa only [d, pentagon_puncture_0, triangle_puncture_0] using (tendsto_const_nhds (x := (1 : ℂ)))
    · change Tendsto (fun k ↦ (d k).puncture 1) atTop (𝓝 (normalizedTriangle.puncture 1))
      simpa only [d, pentagon_puncture_1, triangle_puncture_1] using (tendsto_const_nhds (x := realCayley a))
    · change Tendsto (fun k ↦ (d k).puncture 2) atTop (𝓝 (normalizedTriangle.puncture 1))
      simpa only [d, pentagon_puncture_2, triangle_puncture_1, Function.comp_def] using
        (continuousAt_realCayley a).tendsto.comp (movingMark_tendsto hzeroS)
    · change Tendsto (fun k ↦ (d k).puncture 3) atTop (𝓝 (normalizedTriangle.puncture 2))
      simpa only [d, pentagon_puncture_3, triangle_puncture_2, Function.comp_def] using
        (continuousAt_realCayley b).tendsto.comp (movingRight_tendsto hzeroT)
    · change Tendsto (fun k ↦ (d k).puncture 4) atTop (𝓝 (normalizedTriangle.puncture 2))
      simpa only [d, pentagon_puncture_4, triangle_puncture_2] using (tendsto_const_nhds (x := realCayley b))
  · intro i z hz
    fin_cases i
    · change z ∈ normalizedTriangle.side 0 at hz
      rw [triangle_side_0] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact Eventually.of_forall fun k ↦ ⟨0, real_side_mem (s := s k) (t := t k) (i := 0) hx, rfl⟩
    · change z ∈ normalizedTriangle.side 1 at hz
      rw [triangle_side_1] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact Eventually.of_forall fun k ↦ ⟨1, real_side_mem (s := s k) (t := t k) (i := 1) hx, rfl⟩
    · change z ∈ normalizedTriangle.side 2 at hz
      rw [triangle_side_2] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      filter_upwards [(movingMark_tendsto hzeroS).eventually_lt_const hx.1,
        (movingRight_tendsto hzeroT).eventually_const_lt hx.2] with k hk hrk
      exact ⟨3, real_side_mem (s := s k) (t := t k) (i := 3) ⟨hk, hrk⟩, rfl⟩

private theorem leftInverse_at_moving_real {s x : ℕ → ℝ} {x₀ : ℝ} (hs : ∀ k, 0 < s k)
    (hS : Tendsto s atTop (𝓝 0)) (hX : Tendsto x atTop (𝓝 x₀)) (hx₀ : x₀ ≠ a) :
    Tendsto (fun k ↦ (oneNodeChildGauge (s k) (hs k)).invFun (realCayley (x k))) atTop (𝓝 (1 : ℂ)) := by
  have hne : (x₀ : ℂ) ≠ (a : ℂ) := by exact_mod_cast hx₀
  have hx : Tendsto (fun k ↦ (x k : ℂ)) atTop (𝓝 (x₀ : ℂ)) := Complex.continuous_ofReal.continuousAt.tendsto.comp hX
  have h := (inverseFormula_continuousAt hne).tendsto.comp (hS.prodMk_nhds hx)
  simpa only [Function.comp_def, realCayley, childGauge_inv_clear _ _ (show 0 ≤ ((x _ : ℝ) : ℂ).im by simp),
    inverseFormula_zero hne] using h

private def leftCluster : Fin 5 → Fin 3 := ![0, 1, 2, 0, 0]

private theorem leftCluster_surjective : Surjective leftCluster := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private theorem left_componentLimit {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (hs' : ∀ k, s k < 1 / 4) (ht' : ∀ k, t k < 1 / 4)
    (hz : Tendsto s atTop (𝓝 0)) {t₀ : ℝ} (hT : Tendsto t atTop (𝓝 t₀)) (ht₀ : t₀ < 1 / 4) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) Y
      (fun k ↦ pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)) normalizedTriangle
      (fun k ↦ oneNodeChildGauge (s k) (hs k)) leftCluster := by
  let d (k : ℕ) := pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)
  let f (k : ℕ) := oneNodeChildGauge (s k) (hs k)
  have hquad := child_componentLimit X Y hYL hYR s hs (fun k ↦ (hs' k).trans (by norm_num)) hz
  refine ⟨leftCluster_surjective, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 0)) atTop (𝓝 (normalizedTriangle.puncture 0))
      simpa only [d, pentagon_puncture_0, triangle_puncture_0, f, childGauge_inv_one] using
        (tendsto_const_nhds (x := (1 : ℂ)))
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 1)) atTop (𝓝 (normalizedTriangle.puncture 1))
      have h := hquad.2.2.1 (1 : Fin 4)
      change Tendsto (fun k ↦ (f k).invFun ((gluedQuadrilateral (s k) (hs k) _).puncture 1)) atTop
        (𝓝 (normalizedTriangle.puncture 1)) at h
      simpa only [d, gluedQuadrilateral, pentagon_puncture_1, quadrilateral_puncture_1] using h
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 2)) atTop (𝓝 (normalizedTriangle.puncture 2))
      have h := hquad.2.2.1 (2 : Fin 4)
      change Tendsto (fun k ↦ (f k).invFun ((gluedQuadrilateral (s k) (hs k) _).puncture 2)) atTop
        (𝓝 (normalizedTriangle.puncture 2)) at h
      simpa only [d, gluedQuadrilateral, pentagon_puncture_2, quadrilateral_puncture_2] using h
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 3)) atTop (𝓝 (normalizedTriangle.puncture 0))
      have hRA : a < movingRight t₀ := by
        have hh := mul_lt_mul_of_pos_right (ht₀.trans (by norm_num : (1 / 4 : ℝ) < 1)) separation_pos
        rw [one_mul] at hh
        have hd : separation = b - a := rfl
        unfold movingRight
        linarith
      simpa only [d, pentagon_puncture_3, triangle_puncture_0, f] using
        leftInverse_at_moving_real hs hz (movingRight_tendsto_at hT) hRA.ne'
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 4)) atTop (𝓝 (normalizedTriangle.puncture 0))
      simpa only [d, pentagon_puncture_4, triangle_puncture_0, f] using
        leftInverse_at_moving_real hs hz (tendsto_const_nhds (x := b)) a_lt_b.ne'
  · intro i z hzSide
    fin_cases i
    · change z ∈ normalizedTriangle.side 0 at hzSide
      rw [triangle_side_0] at hzSide
      obtain ⟨x, hx, rfl⟩ := hzSide
      have hLim : Tendsto (fun k ↦ a + s k * (x - a)) atTop (𝓝 a) := by
        simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := a)).add (hz.mul_const (x - a))
      have hh : a < a + separation / 2 := lt_add_of_pos_right _ (half_pos separation_pos)
      filter_upwards [hLim.eventually_lt_const hh] with k hk
      refine ⟨3, ?_, hYR⟩
      change (f k).toFun (realCayley x) ∈ (d k).side 3
      dsimp only [f]
      rw [childGauge_realCayley]
      apply real_side_mem (s := s k) (t := t k) (i := 3)
      have hxb : b < x := hx
      have htBound := mul_lt_mul_of_pos_right (ht' k) separation_pos
      have hl := mul_lt_mul_of_pos_left (sub_lt_sub_right hxb a) (hs k)
      have hd : separation = b - a := rfl
      rw [← hd] at hl
      change movingMark (s k) < a + s k * (x - a) ∧ a + s k * (x - a) < movingRight (t k)
      unfold movingMark movingRight
      exact ⟨by linarith, by linarith⟩
    · change z ∈ normalizedTriangle.side 1 at hzSide
      rw [triangle_side_1] at hzSide
      obtain ⟨x, hx, rfl⟩ := hzSide
      filter_upwards with k
      refine ⟨1, ?_, hYL⟩
      change (f k).toFun (realCayley x) ∈ (d k).side 1
      dsimp only [f]
      rw [childGauge_realCayley]
      apply real_side_mem (s := s k) (t := t k) (i := 1)
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (hs k) (sub_neg.mpr hx))
    · change z ∈ normalizedTriangle.side 2 at hzSide
      rw [triangle_side_2] at hzSide
      obtain ⟨x, hx, rfl⟩ := hzSide
      filter_upwards with k
      refine ⟨2, ?_, rfl⟩
      change (f k).toFun (realCayley x) ∈ (d k).side 2
      dsimp only [f]
      rw [childGauge_realCayley]
      apply real_side_mem (s := s k) (t := t k) (i := 2)
      have hh := mul_lt_mul_of_pos_left (sub_lt_sub_right hx.2 a) (hs k)
      change a < a + s k * (x - a) ∧ a + s k * (x - a) < movingMark (s k)
      unfold movingMark separation
      exact ⟨lt_add_of_pos_right _ (mul_pos (hs k) (sub_pos.mpr hx.1)), by linarith⟩

/-- The right child is included by the conjugated one-node gauge, centered at
its root attachment puncture. -/
def rightGauge (t : ℝ) (ht : 0 < t) : DiscAutomorphism := reflectDiscAutomorphism (oneNodeChildGauge t ht)

private theorem conjugate_realCayley (x : ℝ) : conj (realCayley x) = realCayley (-x) := by
  rw [← phase_boundaryCayleyAngle x, ← phase_boundaryCayleyAngle (-x), boundaryCayleyAngle_neg]
  exact (circlePhase_reflect (boundaryCayleyAngle x)).symm

private theorem rightGauge_realCayley (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (rightGauge t ht).toFun (realCayley x) = realCayley (b + t * (x - b)) := by
  change conj ((oneNodeChildGauge t ht).toFun (conj (realCayley x))) = _
  rw [conjugate_realCayley, childGauge_realCayley, conjugate_realCayley]
  congr 1
  rw [b_eq_neg_a]
  ring

private theorem rightGauge_inv_one (t : ℝ) (ht : 0 < t) : (rightGauge t ht).invFun 1 = 1 := by
  change conj ((oneNodeChildGauge t ht).invFun (conj 1)) = 1
  simp only [map_one, childGauge_inv_one]

private theorem rightInverse_at_moving_real {t x : ℕ → ℝ} {x₀ : ℝ} (ht : ∀ k, 0 < t k)
    (hT : Tendsto t atTop (𝓝 0)) (hX : Tendsto x atTop (𝓝 x₀)) (hx₀ : x₀ ≠ b) :
    Tendsto (fun k ↦ (rightGauge (t k) (ht k)).invFun (realCayley (x k))) atTop (𝓝 (1 : ℂ)) := by
  have hx : -x₀ ≠ a := by
    intro h
    exact hx₀ (by rw [b_eq_neg_a, ← h, neg_neg])
  have h := Complex.continuous_conj.continuousAt.tendsto.comp (leftInverse_at_moving_real ht hT hX.neg hx)
  simpa only [Function.comp_def, rightGauge, reflectDiscAutomorphism, conjugate_realCayley, map_one] using h

private def rightCluster : Fin 5 → Fin 3 := ![0, 0, 0, 1, 2]

private theorem rightCluster_surjective : Surjective rightCluster := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

private theorem right_componentLimit {O : Type} (X Y Z : Fin 3 → O)
    (hZL : X 1 = Z 0) (hZR : X 2 = Z 2) (s t : ℕ → ℝ)
    (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (hs' : ∀ k, s k < 1 / 4) (ht' : ∀ k, t k < 1 / 4)
    (hz : Tendsto t atTop (𝓝 0)) {s₀ : ℝ} (hS : Tendsto s atTop (𝓝 s₀)) (hs₀ : s₀ < 1 / 4) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) Z
      (fun k ↦ pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)) normalizedTriangle
      (fun k ↦ rightGauge (t k) (ht k)) rightCluster := by
  let d (k : ℕ) := pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)
  let f (k : ℕ) := rightGauge (t k) (ht k)
  refine ⟨rightCluster_surjective, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 0)) atTop (𝓝 (normalizedTriangle.puncture 0))
      simpa only [d, pentagon_puncture_0, triangle_puncture_0, f, rightGauge_inv_one] using
        (tendsto_const_nhds (x := (1 : ℂ)))
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 1)) atTop (𝓝 (normalizedTriangle.puncture 0))
      simpa only [d, pentagon_puncture_1, triangle_puncture_0, f] using
        rightInverse_at_moving_real ht hz (tendsto_const_nhds (x := a)) a_lt_b.ne
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 2)) atTop (𝓝 (normalizedTriangle.puncture 0))
      have hsB : movingMark s₀ < b := by
        have hh := mul_lt_mul_of_pos_right (hs₀.trans (by norm_num : (1 / 4 : ℝ) < 1)) separation_pos
        rw [one_mul] at hh
        have hd : separation = b - a := rfl
        unfold movingMark
        linarith
      simpa only [d, pentagon_puncture_2, triangle_puncture_0, f] using
        rightInverse_at_moving_real ht hz (movingMark_tendsto_at hS) hsB.ne
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 3)) atTop (𝓝 (normalizedTriangle.puncture 1))
      refine (tendsto_const_nhds (x := normalizedTriangle.puncture 1)).congr fun k ↦ ?_
      dsimp only [d]
      rw [pentagon_puncture_3]
      have hp := sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary 1)
      have h := (f k).inverse.1 hp
      dsimp only [f] at h
      rw [triangle_puncture_1, rightGauge_realCayley] at h
      have hM : b + t k * (a - b) = movingRight (t k) := by unfold movingRight separation; ring
      rw [hM] at h
      simpa only [triangle_puncture_1, f] using h.symm
    · change Tendsto (fun k ↦ (f k).invFun ((d k).puncture 4)) atTop (𝓝 (normalizedTriangle.puncture 2))
      refine (tendsto_const_nhds (x := normalizedTriangle.puncture 2)).congr fun k ↦ ?_
      dsimp only [d]
      rw [pentagon_puncture_4]
      have hp := sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary 2)
      have h := (f k).inverse.1 hp
      simpa only [f, triangle_puncture_2, rightGauge_realCayley, sub_self, mul_zero, add_zero] using h.symm
  · intro i z hzSide
    fin_cases i
    · change z ∈ normalizedTriangle.side 0 at hzSide
      rw [triangle_side_0] at hzSide
      obtain ⟨x, hx, rfl⟩ := hzSide
      filter_upwards with k
      refine ⟨0, ?_, hZR⟩
      change (f k).toFun (realCayley x) ∈ (d k).side 0
      dsimp only [f]
      rw [rightGauge_realCayley]
      apply real_side_mem (s := s k) (t := t k) (i := 0)
      exact lt_add_of_pos_right _ (mul_pos (ht k) (sub_pos.mpr hx))
    · change z ∈ normalizedTriangle.side 1 at hzSide
      rw [triangle_side_1] at hzSide
      obtain ⟨x, hx, rfl⟩ := hzSide
      have hLim : Tendsto (fun k ↦ b + t k * (x - b)) atTop (𝓝 b) := by
        simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := b)).add (hz.mul_const (x - b))
      have hh : b - separation / 2 < b := sub_lt_self _ (half_pos separation_pos)
      filter_upwards [hLim.eventually_const_lt hh] with k hk
      refine ⟨3, ?_, hZL⟩
      change (f k).toFun (realCayley x) ∈ (d k).side 3
      dsimp only [f]
      rw [rightGauge_realCayley]
      apply real_side_mem (s := s k) (t := t k) (i := 3)
      have hxa : x < a := hx
      have hsBound := mul_lt_mul_of_pos_right (hs' k) separation_pos
      have hr := mul_lt_mul_of_pos_left (sub_lt_sub_right hxa b) (ht k)
      have hab : a - b = -separation := by unfold separation; ring
      rw [hab, mul_neg] at hr
      have hd : separation = b - a := rfl
      change movingMark (s k) < b + t k * (x - b) ∧ b + t k * (x - b) < movingRight (t k)
      unfold movingMark movingRight
      exact ⟨by linarith, by linarith⟩
    · change z ∈ normalizedTriangle.side 2 at hzSide
      rw [triangle_side_2] at hzSide
      obtain ⟨x, hx, rfl⟩ := hzSide
      filter_upwards with k
      refine ⟨4, ?_, rfl⟩
      change (f k).toFun (realCayley x) ∈ (d k).side 4
      dsimp only [f]
      rw [rightGauge_realCayley]
      apply real_side_mem (s := s k) (t := t k) (i := 4)
      have hl := mul_lt_mul_of_pos_left (sub_lt_sub_right hx.1 b) (ht k)
      change movingRight (t k) < b + t k * (x - b) ∧ b + t k * (x - b) < b
      unfold movingRight separation
      exact ⟨by linarith, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (ht k) (sub_neg.mpr hx.2))⟩

private theorem reflect_image_subset_triangle {K : Set ℂ} (h : K ⊆ normalizedTriangle.surface) :
    (conj : ℂ → ℂ) '' K ⊆ normalizedTriangle.surface := by
  rintro _ ⟨z, hz, rfl⟩
  exact reflect_normalizedTriangle_surface (h hz)

private theorem rightGauge_tendsto_root_node (t : ℕ → ℝ) (ht : ∀ k, 0 < t k)
    (hz : Tendsto t atTop (𝓝 0)) (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ normalizedTriangle.surface) :
    TendstoUniformlyOn (fun k ↦ (rightGauge (t k) (ht k)).toFun)
      (fun _ ↦ normalizedTriangle.puncture 2) atTop K := by
  have h := childGauge_tendsto_root_node t ht hz _ (hK.image Complex.continuous_conj)
    (reflect_image_subset_triangle hKS)
  have hr := reflect_tendstoUniformlyOn h
  rw [normalizedTriangle_reflect_puncture (2 : Fin 3)]
  exact hr

private theorem rightGauge_inv_tendsto_output (t : ℕ → ℝ) (ht : ∀ k, 0 < t k)
    (hz : Tendsto t atTop (𝓝 0)) (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ normalizedTriangle.surface) :
    TendstoUniformlyOn (fun k ↦ (rightGauge (t k) (ht k)).invFun)
      (fun _ ↦ normalizedTriangle.puncture 0) atTop K := by
  have h := childGauge_inv_tendsto_child_node t ht hz _ (hK.image Complex.continuous_conj)
    (reflect_image_subset_triangle hKS)
  have hr := reflect_tendstoUniformlyOn h
  rw [normalizedTriangle_reflect_puncture (0 : Fin 3)]
  exact hr

private def gauges (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (v : Fin 3) : DiscAutomorphism :=
  ![DiscAutomorphism.refl, oneNodeChildGauge s hs, rightGauge t ht] v

private theorem pentagon_treeConformalLimit {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2)
    (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (hs' : ∀ k, s k < 1 / 4) (ht' : ∀ k, t k < 1 / 4)
    (hzS : Tendsto s atTop (𝓝 0)) (hzT : Tendsto t atTop (𝓝 0)) :
    TreeConformalLimit (parentLabels X Y Z)
      (fun k ↦ pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)) (tree X Y Z)
      (fun v k ↦ gauges (s k) (t k) (hs k) (ht k) v) := by
  refine ⟨tree_valid X Y Z hYL hYR hZL hZR, by simp [tree], ?_, ?_⟩
  · intro v
    fin_cases v
    · exact ⟨3, 1, rfl, rfl, rootCluster, root_componentLimit X Y Z s t hs ht hs' ht' hzS hzT⟩
    · exact ⟨3, 1, rfl, rfl, leftCluster, left_componentLimit X Y Z hYL hYR s t hs ht hs' ht' hzS hzT (by norm_num)⟩
    · exact ⟨3, 1, rfl, rfl, rightCluster,
        right_componentLimit X Y Z hZL hZR s t hs ht hs' ht' hzT hzS (by norm_num)⟩
  · intro e
    fin_cases e
    · exact ⟨childGauge_tendsto_root_node s hs hzS, childGauge_inv_tendsto_child_node s hs hzS⟩
    · exact ⟨rightGauge_tendsto_root_node t ht hzT, rightGauge_inv_tendsto_output t ht hzT⟩

/-- Both child automorphisms and the root identity use the same positive parent. -/
def sewingGauge (v : Fin 3) (p : SewingParameters 2 0) : DiscAutomorphism := by
  classical
  exact if h : SewingPositive p then gauges (scale p 0) (scale p 1) (scale_pos h 0) (scale_pos h 1) v
    else DiscAutomorphism.refl

private theorem scale_tendsto {seq : ℕ → SewingParameters 2 0} {p : SewingParameters 2 0}
    (hp : Tendsto seq atTop (𝓝 p)) (e : Fin 2) : Tendsto (fun k ↦ scale (seq k) e) atTop (𝓝 (scale p e)) := by
  have hc : Continuous (fun q : SewingParameters 2 0 ↦ scale q e) :=
    contDiff_oneNodeScale.continuous.comp ((continuous_apply e).comp continuous_fst)
  exact hc.continuousAt.tendsto.comp hp

private theorem scale_zero (e : Fin 2) : scale (parameter 0 0) e = 0 := by
  fin_cases e <;> exact oneNodeScale_zero

/-- Every positive sequence tending to the two-edge origin converges to the
actual full labelled tree with both prescribed retained nodes. -/
theorem treeConformalLimit_origin {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (hz : Tendsto seq atTop (𝓝 (parameter 0 0))) :
    TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k)) (tree X Y Z)
      (fun v k ↦ sewingGauge v (seq k)) := by
  have hS : Tendsto (fun k ↦ scale (seq k) 0) atTop (𝓝 0) := by
    simpa only [scale_zero] using scale_tendsto hz 0
  have hT : Tendsto (fun k ↦ scale (seq k) 1) atTop (𝓝 0) := by
    simpa only [scale_zero] using scale_tendsto hz 1
  simpa only [parentDomain, sewingGauge, dite_eq_left (hseq _)] using
    pentagon_treeConformalLimit X Y Z hYL hYR hZL hZR (fun k ↦ scale (seq k) 0) (fun k ↦ scale (seq k) 1)
      (fun k ↦ scale_pos (hseq k) 0) (fun k ↦ scale_pos (hseq k) 1)
      (fun k ↦ scale_lt (seq k) 0) (fun k ↦ scale_lt (seq k) 1) hS hT

/-- The retained vertex uses its original triangle representative. -/
theorem partialTree_child_domain {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) : HEq ((partialTree hT sewn t).domain (1 : Fin 2)) normalizedTriangle := by
  let w : Domain 3 := Fin.cases (leftMergedDomain t) (fun _ ↦ rightMergedDomain t) sewn
  change HEq (DomainTree.contractedDomain (T := tree X Y Z) sewn w (1 : Fin 2)) normalizedTriangle
  unfold DomainTree.contractedDomain
  split
  · rename_i h
    have he : sewn.rev.succ = (0 : Fin 3) := (retainedVertex_child X Y Z sewn).symm.trans h
    exact (Fin.succ_ne_zero _ he).elim
  · apply mpr_heq

/-- The ordered labels of the original retained child. -/
def remainingChildLabels {O : Type} (Y Z : Fin 3 → O) (sewn : Fin 2) : Fin 3 → O :=
  Fin.cases Z (fun _ ↦ Y) sewn

theorem partialTree_child_labels {O : Type} {X Y Z : Fin 3 → O} (hT : (tree X Y Z).Valid)
    (sewn : Fin 2) (t : ℝ) (j : Fin 3) :
    (partialTree hT sewn t).labels (1 : Fin 2)
      (Fin.cast (congrArg (· + 1) (partialTree_arity_child hT sewn t).symm) j) = remainingChildLabels Y Z sewn j := by
  let i := Fin.cast (congrArg (· + 1) (partialTree_arity_child hT sewn t).symm) j
  have hne : sewn.rev.succ ≠ (tree X Y Z).parent sewn := Fin.succ_ne_zero _
  have hv := retainedVertex_child X Y Z sewn
  have H := DomainTree.contractedLabel_at_copy hT sewn hv hne (i := i) (j := j) rfl
  refine H.trans ?_
  fin_cases sewn <;> rfl

private def preceding {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  if i.val = 0 then Fin.last n else ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

private def sideBeginning {n : ℕ} (d : Domain n) (i : Fin (n + 1)) : ℝ :=
  d.angle (preceding i) - (if i.val = 0 then 2 * Real.pi else 0)

private theorem side_image_interval {n : ℕ} (d : Domain n) (i : Fin (n + 1)) :
    d.side i = phase '' Ioo (sideBeginning d i) (d.angle i) := by
  change phase '' Ioo (if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
    else d.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) (d.angle i) = _
  by_cases hi : i.val = 0 <;> simp [sideBeginning, preceding, hi]

private theorem identity_componentLimit_of_angleLimits {O : Type} {n m : ℕ}
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O) (ds : ℕ → Domain (n + 1)) (d : Domain (m + 1))
    (π : Fin (n + 2) → Fin (m + 2)) (chooseSide : Fin (m + 2) → Fin (n + 2))
    (hπ : Surjective π) (hπ₀ : π 0 = 0)
    (hangle : ∀ i, Tendsto (fun k ↦ (ds k).angle i) atTop (𝓝 (d.angle (π i))))
    (hzero : ∀ i, (chooseSide i).val = 0 ↔ i.val = 0)
    (hupper : ∀ i, π (chooseSide i) = i)
    (hlower : ∀ i, π (preceding (chooseSide i)) = preceding i)
    (hlabel : ∀ i, FloerGeometry.sideLabels X (chooseSide i) = FloerGeometry.sideLabels Y i) :
    Floer.V4.ComponentLimit X Y ds d (fun _ ↦ DiscAutomorphism.refl) π := by
  refine ⟨hπ, hπ₀, ?_, ?_⟩
  · intro i
    have hphase : Continuous phase := by unfold phase; fun_prop
    exact hphase.continuousAt.tendsto.comp (hangle i)
  · intro i z hz
    rw [side_image_interval] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    have hlt := hangle (preceding (chooseSide i))
    rw [hlower i] at hlt
    have hstart : Tendsto (fun k ↦ sideBeginning (ds k) (chooseSide i)) atTop (𝓝 (sideBeginning d i)) := by
      simpa only [sideBeginning, hzero i] using hlt.sub_const (if i.val = 0 then 2 * Real.pi else 0)
    have hEnd := hangle (chooseSide i)
    rw [hupper i] at hEnd
    filter_upwards [hstart.eventually_lt_const hθ.1, hEnd.eventually_const_lt hθ.2] with k hk hk'
    refine ⟨chooseSide i, ?_, hlabel i⟩
    change phase θ ∈ (ds k).side (chooseSide i)
    rw [side_image_interval]
    exact ⟨θ, ⟨hk, hk'⟩, rfl⟩

private def changedRootDomain (sewn : Fin 2) (u : ℝ) : Domain 3 :=
  Fin.cases (leftMergedDomain u) (fun _ ↦ rightMergedDomain u) sewn

private theorem changedRootDomain_normalized (sewn : Fin 2) (u : ℝ) :
    changedRootDomain sewn u ∈ NormalizedDomain 3 := by
  fin_cases sewn
  · exact oneNodeParentDomain_normalized _
  · exact oneNodeSecondParentDomain_normalized _

private theorem leftMerged_componentLimit {O : Type} (X Y Z : Fin 3 → O) (r : ℝ) (hr : 0 < r)
    (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (hs' : ∀ k, s k < 1 / 4) (ht' : ∀ k, t k < 1 / 4)
    (hS : Tendsto s atTop (𝓝 (oneNodeScale r))) (hz : Tendsto t atTop (𝓝 0)) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) (oneNodeParentLabels X Y)
      (fun k ↦ pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)) (leftMergedDomain r)
      (fun _ ↦ DiscAutomorphism.refl) ![0,1,2,3,3] := by
  let π : Fin 5 → Fin 4 := ![0,1,2,3,3]
  let j : Fin 4 → Fin 5 := ![0,1,2,3]
  have hπ : Surjective π := by
    intro i
    exact ⟨j i, by fin_cases i <;> rfl⟩
  have hN := changedRootDomain_normalized 0 r
  refine identity_componentLimit_of_angleLimits _ _ _ _ π j hπ rfl ?_ ?_ ?_ ?_ ?_
  · intro i
    have hD : Continuous boundaryCayleyAngle := continuous_boundaryCayleyAngle
    fin_cases i
    · change Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 ((leftMergedDomain r).angle 0))
      rw [show (leftMergedDomain r).angle 0 = 0 from hN.1]
      exact tendsto_const_nhds
    · change Tendsto (fun _ : ℕ ↦ firstAngle) atTop (𝓝 ((leftMergedDomain r).angle 1))
      rw [show (leftMergedDomain r).angle 1 = firstAngle from hN.2.2 1 rfl]
      exact tendsto_const_nhds
    · change Tendsto (fun k ↦ boundaryCayleyAngle (movingMark (s k))) atTop (𝓝 ((leftMergedDomain r).angle 2))
      rw [leftMergedDomain_movingAngle r hr]
      exact hD.continuousAt.tendsto.comp (movingMark_tendsto_at hS)
    · change Tendsto (fun k ↦ boundaryCayleyAngle (movingRight (t k))) atTop (𝓝 ((leftMergedDomain r).angle 3))
      rw [show (leftMergedDomain r).angle 3 = lastAngle from hN.2.1,
        ← (show boundaryCayleyAngle b = lastAngle from boundaryCayleyAngle_b)]
      exact hD.continuousAt.tendsto.comp (movingRight_tendsto hz)
    · change Tendsto (fun _ : ℕ ↦ lastAngle) atTop (𝓝 ((leftMergedDomain r).angle 3))
      rw [show (leftMergedDomain r).angle 3 = lastAngle from hN.2.1]
      exact tendsto_const_nhds
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

private theorem rightMerged_componentLimit {O : Type} (X Y Z : Fin 3 → O) (u : ℝ) (hu : 0 < u)
    (s t : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k) (hs' : ∀ k, s k < 1 / 4) (ht' : ∀ k, t k < 1 / 4)
    (hz : Tendsto s atTop (𝓝 0)) (hT : Tendsto t atTop (𝓝 (oneNodeScale u))) :
    Floer.V4.ComponentLimit (parentLabels X Y Z) (oneNodeSecondParentLabels X Z)
      (fun k ↦ pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)) (rightMergedDomain u)
      (fun _ ↦ DiscAutomorphism.refl) ![0,1,1,2,3] := by
  let π : Fin 5 → Fin 4 := ![0,1,1,2,3]
  let j : Fin 4 → Fin 5 := ![0,1,3,4]
  have hπ : Surjective π := by
    intro i
    exact ⟨j i, by fin_cases i <;> rfl⟩
  have hN := changedRootDomain_normalized 1 u
  refine identity_componentLimit_of_angleLimits _ _ _ _ π j hπ rfl ?_ ?_ ?_ ?_ ?_
  · intro i
    have hD : Continuous boundaryCayleyAngle := continuous_boundaryCayleyAngle
    fin_cases i
    · change Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 ((rightMergedDomain u).angle 0))
      rw [show (rightMergedDomain u).angle 0 = 0 from hN.1]
      exact tendsto_const_nhds
    · change Tendsto (fun _ : ℕ ↦ firstAngle) atTop (𝓝 ((rightMergedDomain u).angle 1))
      rw [show (rightMergedDomain u).angle 1 = firstAngle from hN.2.2 1 rfl]
      exact tendsto_const_nhds
    · change Tendsto (fun k ↦ boundaryCayleyAngle (movingMark (s k))) atTop (𝓝 ((rightMergedDomain u).angle 1))
      rw [show (rightMergedDomain u).angle 1 = firstAngle from hN.2.2 1 rfl,
        ← (show boundaryCayleyAngle a = firstAngle from boundaryCayleyAngle_a)]
      exact hD.continuousAt.tendsto.comp (movingMark_tendsto hz)
    · change Tendsto (fun k ↦ boundaryCayleyAngle (movingRight (t k))) atTop (𝓝 ((rightMergedDomain u).angle 2))
      rw [rightMergedDomain_movingAngle u hu]
      exact hD.continuousAt.tendsto.comp (movingRight_tendsto_at hT)
    · change Tendsto (fun _ : ℕ ↦ lastAngle) atTop (𝓝 ((rightMergedDomain u).angle 3))
      rw [show (rightMergedDomain u).angle 3 = lastAngle from hN.2.1]
      exact tendsto_const_nhds
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> rfl

private theorem surface_eq_of_heq_domains {n m : ℕ} (h : n = m) {d : Domain n} {e : Domain m}
    (he : HEq d e) : d.surface = e.surface := by
  cases h
  rw [eq_of_heq he]

private theorem puncture_eq_of_heq_domains {n m : ℕ} (h : n = m) {d : Domain n} {e : Domain m}
    (he : HEq d e) {i : Fin (n + 1)} {j : Fin (m + 1)} (hv : i.val = j.val) : d.puncture i = e.puncture j := by
  cases h
  rw [eq_of_heq he, Fin.ext hv]

private def mergedNodeIndex (sewn : Fin 2) : Fin 4 := if sewn = 0 then 3 else 1

private theorem changedRootDomain_node (sewn : Fin 2) (u : ℝ) :
    (changedRootDomain sewn u).puncture (mergedNodeIndex sewn) = normalizedTriangle.puncture sewn.rev.succ := by
  fin_cases sewn
  · exact normalized_anchor_puncture (changedRootDomain 0 u) (changedRootDomain_normalized 0 u) 2
  · exact normalized_anchor_puncture (changedRootDomain 1 u) (changedRootDomain_normalized 1 u) 1

private theorem changedRootDomain_surface_subset (sewn : Fin 2) (u : ℝ) :
    (changedRootDomain sewn u).surface ⊆ normalizedTriangle.surface := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨anchorIndex i,
    (normalized_anchor_puncture (changedRootDomain sewn u) (changedRootDomain_normalized sewn u) i).trans hi⟩

private def partialGauges (g : ℕ → DiscAutomorphism) (v : Fin 2) (k : ℕ) : DiscAutomorphism :=
  Fin.cases DiscAutomorphism.refl (fun _ ↦ g k) v

private theorem partialTree_limit_of_components {O : Type} {X Y Z : Fin 3 → O}
    (hT : (tree X Y Z).Valid) (sewn : Fin 2) (u : ℝ) (ds : ℕ → Domain 4)
    (g : ℕ → DiscAutomorphism) (πR : Fin 5 → Fin 4) (πC : Fin 5 → Fin 3)
    (hR : Floer.V4.ComponentLimit (parentLabels X Y Z) (mergedRootLabels X Y Z sewn) ds (changedRootDomain sewn u)
      (fun _ ↦ DiscAutomorphism.refl) πR)
    (hC : Floer.V4.ComponentLimit (parentLabels X Y Z) (remainingChildLabels Y Z sewn) ds normalizedTriangle g πC)
    (hToRoot : ∀ K : Set ℂ, IsCompact K → K ⊆ normalizedTriangle.surface →
      TendstoUniformlyOn (fun k ↦ (g k).toFun) (fun _ ↦ normalizedTriangle.puncture sewn.rev.succ) atTop K)
    (hToChild : ∀ K : Set ℂ, IsCompact K → K ⊆ normalizedTriangle.surface →
      TendstoUniformlyOn (fun k ↦ (g k).invFun) (fun _ ↦ normalizedTriangle.puncture 0) atTop K) :
    TreeConformalLimit (parentLabels X Y Z) ds (partialTree hT sewn u) (partialGauges g) := by
  let U := partialTree hT sewn u
  let E := changedRootDomain sewn u
  have hA0 : U.arity (0 : Fin 2) = 3 := partialTree_arity_root hT sewn u
  have hA1 : U.arity (1 : Fin 2) = 2 := partialTree_arity_child hT sewn u
  have hD0 : HEq (U.domain (0 : Fin 2)) E := partialTree_root_domain hT sewn u
  have hD1 : HEq (U.domain (1 : Fin 2)) normalizedTriangle := partialTree_child_domain hT sewn u
  let rootDomain : Domain 3 := hA0 ▸ U.domain (0 : Fin 2)
  let childDomain : Domain 2 := hA1 ▸ U.domain (1 : Fin 2)
  have hRDom : rootDomain = E := eq_of_heq ((eqRec_heq hA0 _).trans hD0)
  have hCDom : childDomain = normalizedTriangle := eq_of_heq ((eqRec_heq hA1 _).trans hD1)
  have hRLabel : (fun i : Fin 4 ↦ U.labels (0 : Fin 2) (Fin.cast (congrArg (· + 1) hA0.symm) i)) =
      mergedRootLabels X Y Z sewn := funext (partialTree_root_labels hT sewn u)
  have hCLabel : (fun i : Fin 3 ↦ U.labels (1 : Fin 2) (Fin.cast (congrArg (· + 1) hA1.symm) i)) =
      remainingChildLabels Y Z sewn := funext (partialTree_child_labels hT sewn u)
  refine ⟨partialTree_valid hT sewn u, ?_, ?_, ?_⟩
  · have harity : U.arity = (![3, 2] : Fin 2 → ℕ) := by
      funext v
      fin_cases v
      · exact hA0
      · exact hA1
    change (4 : ℕ) = (∑ v : Fin 2, U.arity v) - 1
    rw [harity]
    decide
  · intro v
    change Fin 2 at v
    fin_cases v
    · refine ⟨3, 2, rfl, hA0, πR, ?_⟩
      change Floer.V4.ComponentLimit (parentLabels X Y Z)
        (fun i : Fin 4 ↦ U.labels (0 : Fin 2) (Fin.cast (congrArg (· + 1) hA0.symm) i))
        ds rootDomain (fun _ ↦ DiscAutomorphism.refl) πR
      rw [hRLabel, hRDom]
      exact hR
    · refine ⟨3, 1, rfl, hA1, πC, ?_⟩
      change Floer.V4.ComponentLimit (parentLabels X Y Z)
        (fun i : Fin 3 ↦ U.labels (1 : Fin 2) (Fin.cast (congrArg (· + 1) hA1.symm) i))
        ds childDomain g πC
      rw [hCLabel, hCDom]
      exact hC
  · intro e
    have he : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) e 0
    subst e
    have hpar : U.parent (0 : Fin 1) = (0 : Fin 2) := partialTree_parent hT sewn u
    have hAr : U.arity (U.parent (0 : Fin 1)) = 3 := by rw [hpar]; exact hA0
    have hDr : HEq (U.domain (U.parent (0 : Fin 1))) E := by rw [hpar]; exact hD0
    have hSRoot := surface_eq_of_heq_domains hAr hDr
    have hSChild := surface_eq_of_heq_domains hA1 hD1
    have hMarkR : (U.domain (U.parent (0 : Fin 1))).puncture (U.slot (0 : Fin 1)).succ =
        normalizedTriangle.puncture sewn.rev.succ := by
      refine (puncture_eq_of_heq_domains hAr hDr (j := mergedNodeIndex sewn) ?_).trans (changedRootDomain_node sewn u)
      rw [Fin.val_succ, partialTree_retained_slot hT sewn u]
      fin_cases sewn <;> rfl
    have hMarkC : (U.domain (1 : Fin 2)).puncture 0 = normalizedTriangle.puncture 0 :=
      puncture_eq_of_heq_domains hA1 hD1 rfl
    constructor
    · intro K hK hKS
      change K ⊆ (U.domain (1 : Fin 2)).surface at hKS
      rw [hSChild] at hKS
      change TendstoUniformlyOn
        (fun k z ↦ (partialGauges g (U.parent (0 : Fin 1)) k).invFun ((g k).toFun z))
        (fun _ ↦ (U.domain (U.parent (0 : Fin 1))).puncture (U.slot (0 : Fin 1)).succ) atTop K
      rw [hMarkR, hpar]
      exact hToRoot K hK hKS
    · intro K hK hKS
      change K ⊆ (U.domain (U.parent (0 : Fin 1))).surface at hKS
      rw [hSRoot] at hKS
      change TendstoUniformlyOn
        (fun k z ↦ (g k).invFun ((partialGauges g (U.parent (0 : Fin 1)) k).toFun z))
        (fun _ ↦ (U.domain (1 : Fin 2)).puncture 0) atTop K
      rw [hMarkC, hpar]
      exact hToChild K hK (hKS.trans (changedRootDomain_surface_subset sewn u))

/-- The parameter in which only the selected edge has positive gluing length coordinate. -/
def partialParameter (sewn : Fin 2) (u : ℝ) : SewingParameters 2 0 :=
  Fin.cases (parameter u 0) (fun _ ↦ parameter 0 u) sewn

/-- Positive domains approaching either codimension-one face converge to the
actual contraction, with its exact remaining attachment slot and labels. -/
theorem treeConformalLimit_partial {O : Type} (X Y Z : Fin 3 → O)
    (hYL : X 0 = Y 0) (hYR : X 1 = Y 2) (hZL : X 1 = Z 0) (hZR : X 2 = Z 2)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    (sewn : Fin 2) (u : ℝ) (hu : 0 < u) (hlim : Tendsto seq atTop (𝓝 (partialParameter sewn u))) :
    ∃ φ, TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k))
      (partialTree (tree_valid X Y Z hYL hYR hZL hZR) sewn u) φ := by
  let hT := tree_valid X Y Z hYL hYR hZL hZR
  let s (k : ℕ) := scale (seq k) 0
  let t (k : ℕ) := scale (seq k) 1
  have hs (k : ℕ) : 0 < s k := scale_pos (hseq k) 0
  have ht (k : ℕ) : 0 < t k := scale_pos (hseq k) 1
  have hs' (k : ℕ) : s k < 1 / 4 := scale_lt (seq k) 0
  have ht' (k : ℕ) : t k < 1 / 4 := scale_lt (seq k) 1
  let ds (k : ℕ) := pentagon (s k) (t k) (hs k) (ht k) (hs' k) (ht' k)
  have hds : (fun k ↦ parentDomain (seq k)) = ds := funext (fun k ↦ parentDomain_positive (hseq k))
  rw [hds]
  fin_cases sewn
  · have hL : Tendsto s atTop (𝓝 (oneNodeScale u)) := scale_tendsto hlim 0
    have hR : Tendsto t atTop (𝓝 0) := by
      have h := scale_tendsto hlim 1
      change Tendsto t atTop (𝓝 (oneNodeScale 0)) at h
      rwa [oneNodeScale_zero] at h
    refine ⟨_, partialTree_limit_of_components hT 0 u ds _ _ _
      (leftMerged_componentLimit X Y Z u hu s t hs ht hs' ht' hL hR)
      (right_componentLimit X Y Z hZL hZR s t hs ht hs' ht' hR hL (oneNodeScale_lt _))
      (rightGauge_tendsto_root_node t ht hR) (rightGauge_inv_tendsto_output t ht hR)⟩
  · have hR : Tendsto t atTop (𝓝 (oneNodeScale u)) := scale_tendsto hlim 1
    have hL : Tendsto s atTop (𝓝 0) := by
      have h := scale_tendsto hlim 0
      change Tendsto s atTop (𝓝 (oneNodeScale 0)) at h
      rwa [oneNodeScale_zero] at h
    refine ⟨_, partialTree_limit_of_components hT 1 u ds _ _ _
      (rightMerged_componentLimit X Y Z u hu s t hs ht hs' ht' hL hR)
      (left_componentLimit X Y Z hYL hYR s t hs ht hs' ht' hL hR (oneNodeScale_lt _))
      (childGauge_tendsto_root_node s hs hL) (childGauge_inv_tendsto_child_node s hs hL)⟩

private theorem parentDomain_tendsto_positive {seq : ℕ → SewingParameters 2 0} {p : SewingParameters 2 0}
    (hseq : ∀ k, SewingPositive (seq k)) (hp : SewingPositive p) (hlim : Tendsto seq atTop (𝓝 p)) :
    Tendsto (fun k ↦ parentDomain (seq k)) atTop (𝓝 (parentDomain p)) := by
  have hI : IsInducing (fun d : Domain 4 ↦ d.angle) := ⟨rfl⟩
  apply hI.tendsto_nhds_iff.mpr
  rw [tendsto_pi_nhds]
  intro i
  change Tendsto (fun k ↦ (parentDomain (seq k)).angle i) atTop (𝓝 ((parentDomain p).angle i))
  simp only [parentDomain, dite_eq_left (hseq _), dite_eq_left hp]
  have hB : Continuous boundaryCayleyAngle := continuous_boundaryCayleyAngle
  fin_cases i
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact hB.continuousAt.tendsto.comp (movingMark_tendsto_at (scale_tendsto hlim 0))
  · exact hB.continuousAt.tendsto.comp (movingRight_tendsto_at (scale_tendsto hlim 1))
  · exact tendsto_const_nhds

/-- With both edges sewn the actual pentagon is the sole component. -/
@[expose] def smoothedTree {O : Type} (X Y Z : Fin 3 → O) (p : SewingParameters 2 0) : DomainTree O where
  edges := 0
  arity := fun _ ↦ 4
  domain := fun _ ↦ parentDomain p
  labels := fun _ ↦ parentLabels X Y Z
  parent := Fin.elim0
  slot := Fin.elim0

private theorem smoothedTree_valid {O : Type} (X Y Z : Fin 3 → O) (p : SewingParameters 2 0) :
    (smoothedTree X Y Z p).Valid :=
  ⟨fun _ ↦ (by decide : 2 ≤ (4 : ℕ)), fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e⟩

/-- A positive limit stays in the actual smoothed one-vertex stratum. -/
theorem treeConformalLimit_positive {O : Type} (X Y Z : Fin 3 → O)
    (seq : ℕ → SewingParameters 2 0) (hseq : ∀ k, SewingPositive (seq k))
    {p : SewingParameters 2 0} (hp : SewingPositive p) (hlim : Tendsto seq atTop (𝓝 p)) :
    TreeConformalLimit (parentLabels X Y Z) (fun k ↦ parentDomain (seq k)) (smoothedTree X Y Z p)
      (fun _ _ ↦ DiscAutomorphism.refl) := by
  refine ⟨smoothedTree_valid X Y Z p, by simp [smoothedTree], ?_, fun e ↦ Fin.elim0 e⟩
  intro v
  exact ⟨3, 3, rfl, rfl, id, componentLimit_of_tendsto_domain (parentLabels X Y Z)
    (fun k ↦ parentDomain (seq k)) (parentDomain p) (parentDomain_tendsto_positive hseq hp hlim)⟩

end JainFirst.NativeInterface.V2.TwoEdgeCorner
