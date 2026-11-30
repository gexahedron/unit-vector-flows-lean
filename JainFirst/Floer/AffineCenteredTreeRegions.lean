module

public import JainFirst.NativeInterface.V2.AffineTreePaths

/-! A finite rooted cover with nested incoming collars and disjoint sibling collars. -/

public noncomputable section

open Function Set

namespace JainFirst.NativeInterface.V2.DomainTree

variable {O X : Type} (T : DomainTree O) (outer inner : Fin T.edges → Set X)

/-- The root has the whole source. At any other vertex use its incoming outer collar. -/
def incomingCollar (v : Fin (T.edges + 1)) : Set X := Fin.cases univ outer v

@[simp] theorem incomingCollar_zero : T.incomingCollar outer 0 = univ := by
  unfold incomingCollar
  rfl

@[simp] theorem incomingCollar_succ (e : Fin T.edges) : T.incomingCollar outer e.succ = outer e := by
  unfold incomingCollar
  rfl

/-- The cut retained at a vertex excludes the inner collars of its outgoing branches. -/
def rootedCollarRegion (v : Fin (T.edges + 1)) : Set X :=
  {x | x ∈ T.incomingCollar outer v ∧ ∀ e, T.parent e = v → x ∉ inner e}

/-- The inner collars lie in their corresponding outer collars, so a maximal
active vertex contains the point in its retained region. -/
theorem rootedCollarRegion_cover (hT : T.Valid) (hIO : ∀ e, inner e ⊆ outer e) :
    (⋃ v, T.rootedCollarRegion outer inner v) = univ := by
  classical
  apply subset_antisymm (subset_univ _)
  intro x _
  let S := (Finset.univ : Finset (Fin (T.edges + 1))).filter (fun v ↦ x ∈ T.incomingCollar outer v)
  have h0 : (0 : Fin (T.edges + 1)) ∈ S := by simp [S]
  let hS : S.Nonempty := ⟨0,h0⟩
  let v := S.max' hS
  have hv : x ∈ T.incomingCollar outer v := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  refine mem_iUnion.mpr ⟨v,hv,?_⟩
  intro e he hx
  have heS : e.succ ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa only [incomingCollar_succ] using hIO e hx⟩
  have hmax : e.succ ≤ v := Finset.le_max' _ _ heS
  exact (hT.2.1 e).not_ge (he ▸ hmax)

variable (hIO : ∀ e, inner e ⊆ outer e)
  (hNested : ∀ e f, T.parent f = e.succ → outer f ⊆ inner e)

include hIO hNested

private theorem incomingCollar_parent (e : Fin T.edges) {x : X} (hx : x ∈ outer e) :
    x ∈ T.incomingCollar outer (T.parent e) := by
  rcases Fin.eq_zero_or_eq_succ (T.parent e) with h | ⟨f,h⟩
  · rw [h, incomingCollar_zero]
    exact mem_univ _
  · rw [h, incomingCollar_succ]
    exact hIO f (hNested f e h hx)

private theorem incomingCollar_of_path {a w : Fin (T.edges + 1)} (p : DownPath T a w)
    {x : X} (hx : x ∈ T.incomingCollar outer w) : x ∈ T.incomingCollar outer a := by
  revert hx
  induction p with
  | nil _ => exact id
  | cons e he _ ih =>
    intro hx
    have hxE := ih hx
    rw [incomingCollar_succ] at hxE
    rw [← he]
    exact T.incomingCollar_parent outer inner hIO hNested e hxE

private theorem adjacent_of_path {v w : Fin (T.edges + 1)} (p : DownPath T v w) (hne : v ≠ w)
    {x : X} (hv : x ∈ T.rootedCollarRegion outer inner v) (hw : x ∈ T.rootedCollarRegion outer inner w) :
    ∃ e : Fin T.edges, T.parent e = v ∧ e.succ = w := by
  cases p with
  | nil _ => exact (hne rfl).elim
  | cons e he p =>
    refine ⟨e,he,?_⟩
    cases p with
    | nil _ => rfl
    | cons f hf p =>
      have hx := T.incomingCollar_of_path outer inner hIO hNested p hw.1
      rw [incomingCollar_succ] at hx
      exact (hv.2 e he (hNested e f hf hx)).elim

/-- Nested collars with disjoint siblings overlap only between adjacent
vertices, where their common set belongs to the prescribed neck. -/
theorem rootedCollarRegion_overlap_adjacent (hT : T.Valid)
    (hSiblings : ∀ e f, T.parent e = T.parent f → e ≠ f → Disjoint (outer e) (outer f))
    {v w : Fin (T.edges + 1)} (hne : v ≠ w) {x : X}
    (hv : x ∈ T.rootedCollarRegion outer inner v) (hw : x ∈ T.rootedCollarRegion outer inner w) :
    (∃ e : Fin T.edges, T.parent e = v ∧ e.succ = w) ∨ (∃ e : Fin T.edges, T.parent e = w ∧ e.succ = v) := by
  obtain ⟨_,p⟩ := (DownPath.fromRoot T hT v).fork (DownPath.fromRoot T hT w)
  cases p with
  | left p => exact Or.inl (T.adjacent_of_path outer inner hIO hNested p hne hv hw)
  | right e he p => exact Or.inr (T.adjacent_of_path outer inner hIO hNested (.cons e he p) hne.symm hw hv)
  | split e f he hf hne p q =>
    have hv' := T.incomingCollar_of_path outer inner hIO hNested p hv.1
    have hw' := T.incomingCollar_of_path outer inner hIO hNested q hw.1
    rw [incomingCollar_succ] at hv' hw'
    exact (Set.disjoint_left.mp (hSiblings e f (he.trans hf.symm) hne) hv' hw').elim

end JainFirst.NativeInterface.V2.DomainTree
