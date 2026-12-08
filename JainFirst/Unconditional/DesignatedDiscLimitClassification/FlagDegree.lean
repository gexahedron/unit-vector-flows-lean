module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.TreeDegree
public import JainFirst.NativeInterface.V2.Boundary
public import Mathlib.Data.List.Dedup
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.TreeDegree

/-! Read the exact graph degree from the flags used in native building
stability. It gives lower degree bounds on ghost discs and spheres;
boundary-marked ghost discs cannot be valence two. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- The exact ordinary node flags; a breaking flag is not a marked node. -/
abbrev nativeNodeFlags (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1)) :
    List (OnePoint ℂ) :=
  graphFlags B.val.parent Fin.succ B.val.link (fun _ _ ↦ none) v

theorem nativeNodeFlags_length_le_degree (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1)) :
    (nativeNodeFlags B v).length ≤ treeDegree B.val.parent v := by
  classical
  unfold nativeNodeFlags graphFlags treeDegree
  simp only [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_le_sum
  intro e _
  cases he : B.val.link e <;>
    by_cases hl : B.val.parent e = v <;> by_cases hr : e.succ = v <;> simp [hl,hr] <;> simp [he]

/-- Every listed node flag belongs to one actual incident native node. -/
theorem mem_nativeNodeFlags_iff
    (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1)) (w : OnePoint ℂ) :
    w ∈ nativeNodeFlags B v ↔
      ∃ e p q, B.val.link e = .node p q ∧
        ((B.val.parent e = v ∧ w = p) ∨ (e.succ = v ∧ w = q)) := by
  classical
  unfold nativeNodeFlags graphFlags
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l,hl,hw⟩
    obtain ⟨e,rfl⟩ := List.mem_ofFn.1 hl
    cases hLink : B.val.link e with
    | breaking i j =>
        simp [hLink] at hw
    | node p q =>
        refine ⟨e,p,q,hLink,?_⟩
        by_cases h₀ : B.val.parent e = v <;> by_cases h₁ : e.succ = v <;>
          simp [hLink,h₀,h₁] at hw ⊢ <;> exact hw
  · rintro ⟨e,p,q,hLink,hSide⟩
    refine ⟨_,List.mem_ofFn.2 ⟨e,rfl⟩,?_⟩
    rcases hSide with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · simp [hLink,he]
    · simp [hLink,he]

/-- A stable flag contributes at most twice its unweighted length. -/
theorem specialPointCount_le_twice_length (K : Set (OnePoint ℂ)) (l : List (OnePoint ℂ)) :
    specialPointCount K l ≤ 2*l.length := by
  classical
  have h : ∀ s : List (OnePoint ℂ), (s.map (fun p ↦ if p ∈ K then (1:ℕ) else 2)).sum ≤
      2*s.length := by
    intro s
    induction s with
    | nil => simp
    | cons p s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have hp : (if p ∈ K then (1:ℕ) else 2) ≤ 2 := by split <;> decide
      omega
  calc
    specialPointCount K l ≤ 2*l.dedup.length := h l.dedup
    _ ≤ 2*l.length := Nat.mul_le_mul_left _ l.dedup_sublist.length_le

/-- If all the actual marked nodes are boundary nodes, each contributes
just one (and a duplicate can only lower the count). -/
theorem specialPointCount_le_length_of_boundary
    (K : Set (OnePoint ℂ)) (l : List (OnePoint ℂ)) (hK : ∀ w ∈ l,w ∈ K) :
    specialPointCount K l ≤ l.length := by
  classical
  have h : ∀ s : List (OnePoint ℂ), (∀ w ∈ s,w ∈ K) →
      (s.map (fun p ↦ if p ∈ K then (1:ℕ) else 2)).sum = s.length := by
    intro s
    induction s with
    | nil => simp
    | cons w s ih =>
      intro hs
      have hw := hs w (List.mem_cons_self)
      have htail : ∀ v ∈ s,v ∈ K := fun v hv ↦ hs v (List.mem_cons_of_mem _ hv)
      simp [hw,ih htail,Nat.add_comm]
  have h' := h l.dedup (fun w hw ↦ hK w (List.mem_dedup.1 hw))
  exact h'.le.trans l.dedup_sublist.length_le

/-- An actual constant zero-ended component has degree at least two, even
before the geometric location of its marks is known. -/
theorem native_constant_bubble_degree_ge_two
    (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1))
    (hLen : ((B.val.component v).ends D J).length = 0)
    (hConst : ∃ x, ∀ w ∈ (B.val.component v).source D J,
      (B.val.component v).map D J w = x) :
    2 ≤ treeDegree B.val.parent v := by
  have h := B.property.2.2.2.2 v hConst
  have h2 := (specialPointCount_le_twice_length ((B.val.component v).boundary D J)
    (nativeNodeFlags B v)).trans
      (Nat.mul_le_mul_left _ (nativeNodeFlags_length_le_degree B v))
  have h3 : 3 ≤ (B.val.component v).stabilityThreshold D J := by
    cases he : B.val.component v <;> simp [BuildingComponent.stabilityThreshold]
  change (B.val.component v).stabilityThreshold D J ≤ _ +
    specialPointCount ((B.val.component v).boundary D J) (nativeNodeFlags B v) at h
  omega

/-- An actual constant spherical ghost has degree at least three under
the bare building validity; each incident flag accounts for at most two. -/
theorem native_constant_sphere_degree_ge_three
    (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1))
    (hThreshold : (B.val.component v).stabilityThreshold D J = 6)
    (hLen : ((B.val.component v).ends D J).length = 0)
    (hConst : ∃ x, ∀ w ∈ (B.val.component v).source D J,
      (B.val.component v).map D J w = x) :
    3 ≤ treeDegree B.val.parent v := by
  have h := B.property.2.2.2.2 v hConst
  have h2 := (specialPointCount_le_twice_length ((B.val.component v).boundary D J)
    (nativeNodeFlags B v)).trans
      (Nat.mul_le_mul_left _ (nativeNodeFlags_length_le_degree B v))
  change (B.val.component v).stabilityThreshold D J ≤ _ +
    specialPointCount ((B.val.component v).boundary D J) (nativeNodeFlags B v) at h
  omega

/-- A constant zero-ended ghost with only boundary flags also has degree
at least three. The input records its actual marks, not any substitute
count. -/
theorem native_constant_boundary_ghost_degree_ge_three
    (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1))
    (hLen : ((B.val.component v).ends D J).length = 0)
    (hConst : ∃ x, ∀ w ∈ (B.val.component v).source D J,
      (B.val.component v).map D J w = x)
    (hBoundary : ∀ p ∈ nativeNodeFlags B v, p ∈ (B.val.component v).boundary D J) :
    3 ≤ treeDegree B.val.parent v := by
  have h := B.property.2.2.2.2 v hConst
  have h2 := (specialPointCount_le_length_of_boundary ((B.val.component v).boundary D J)
    (nativeNodeFlags B v) hBoundary).trans (nativeNodeFlags_length_le_degree B v)
  have h3 : 3 ≤ (B.val.component v).stabilityThreshold D J := by
    cases he : B.val.component v <;> simp [BuildingComponent.stabilityThreshold]
  change (B.val.component v).stabilityThreshold D J ≤ _ +
    specialPointCount ((B.val.component v).boundary D J) (nativeNodeFlags B v) at h
  omega

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_constant_bubble_degree_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_constant_bubble_degree_ge_two

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_constant_sphere_degree_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_constant_sphere_degree_ge_three

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_constant_boundary_ghost_degree_ge_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_constant_boundary_ghost_degree_ge_three
