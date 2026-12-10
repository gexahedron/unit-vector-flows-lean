module

public import JainFirst.Topology.CompactPathArcsBasic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-!
# Arcs inside compact paths with real local coordinates

On a path lying in one real chart, the intermediate value theorem puts the
coordinate interval between the endpoints inside the original path image.
Pulling back its affine parametrization gives an injective path whenever the
endpoints differ. A finite subdivision subordinate to real charts and the
last-intersection concatenation theorem then give the same conclusion for
an arbitrary path. The image is only required to be contained in the old
path image; no equality with that full image is asserted.
-/

public noncomputable section

open Function Set
open scoped unitInterval

namespace JainFirst.Topology.CompactPathArcs

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A path contained in a single real chart has an endpoint arc inside its
own image. The intermediate value theorem supplies containment of every
point of the coordinate segment, including when the coordinate orientation
of the endpoints is reversed. -/
theorem arcJoinedIn_of_range_subset_chart (h : Path x y)
    (e : OpenPartialHomeomorph X ℝ) (hsource : range h ⊆ e.source) :
    ArcJoinedIn (range h) x y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  have hx : x ∈ e.source := hsource ⟨0, h.source⟩
  have hy : y ∈ e.source := hsource ⟨1, h.target⟩
  have hcoord : e x ≠ e y := fun heq ↦ hxy (e.injOn hx hy heq)
  let g : unitInterval → ℝ := fun t ↦ e (h t)
  have hg : Continuous g :=
    e.continuousOn.comp_continuous h.continuous
      (fun t ↦ hsource (mem_range_self t))
  let l : unitInterval → ℝ := fun t ↦ (1 - (t : ℝ)) * e x + (t : ℝ) * e y
  have hl : Continuous l := by
    dsimp [l]
    fun_prop
  have hseg (t : unitInterval) : l t ∈ range g := by
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    rcases le_total (e x) (e y) with hle | hle
    · apply intermediate_value_univ (0 : unitInterval) 1 hg
      change g 0 ≤ l t ∧ l t ≤ g 1
      simp only [g, h.source, h.target]
      constructor <;> dsimp [l] <;> nlinarith
    · apply intermediate_value_univ (1 : unitInterval) 0 hg
      change g 1 ≤ l t ∧ l t ≤ g 0
      simp only [g, h.source, h.target]
      constructor <;> dsimp [l] <;> nlinarith
  have htarget (t : unitInterval) : l t ∈ e.target := by
    obtain ⟨u, hu⟩ := hseg t
    rw [← hu]
    exact e.map_source (hsource (mem_range_self u))
  let p : Path x y :=
    { toFun := fun t ↦ e.symm (l t)
      continuous_toFun := e.symm.continuousOn.comp_continuous hl htarget
      source' := by simpa [l] using e.left_inv hx
      target' := by simpa [l] using e.left_inv hy }
  have hp : Injective p := by
    intro u v huv
    have heq : l u = l v := e.symm.injOn (htarget u) (htarget v) huv
    have hmul : ((u : ℝ) - v) * (e y - e x) = 0 := by
      dsimp [l] at heq
      nlinarith [heq]
    apply Subtype.ext
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hcoord.symm))
  refine Or.inr ⟨p, hp, ?_⟩
  rintro z ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := hseg t
  refine ⟨u, ?_⟩
  change h u = e.symm (l t)
  rw [← hu]
  exact (e.left_inv (hsource (mem_range_self u))).symm

variable [T2Space X]

/-- A path whose image has real local charts joins its endpoints by an arc
contained in the very same path image, allowing equal endpoints as the
degenerate case. Compactness of its parameter interval gives a finite
subdivision; the construction does not classify the ambient one-manifold. -/
theorem arcJoinedIn_range_of_real_charts (h : Path x y)
    (hcharts : ∀ z ∈ range h, ∃ e : OpenPartialHomeomorph X ℝ, z ∈ e.source) :
    ArcJoinedIn (range h) x y := by
  classical
  choose e he using fun t : unitInterval ↦ hcharts (h t) (mem_range_self t)
  let cover : unitInterval → Set unitInterval := fun t ↦ h ⁻¹' (e t).source
  have hopen (t : unitInterval) : IsOpen (cover t) :=
    (e t).open_source.preimage h.continuous
  have hcover : univ ⊆ ⋃ t, cover t := by
    intro t _
    exact mem_iUnion.mpr ⟨t, he t⟩
  obtain ⟨time, hzero, hmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen hcover
  have hstep (n : ℕ) :
      ArcJoinedIn (range h) (h (time n)) (h (time (n + 1))) := by
    obtain ⟨i, hi⟩ := hsub n
    have hab : time n ≤ time (n + 1) := hmono (Nat.le_succ n)
    have hsource : range (affineSubpath h (time n) (time (n + 1))) ⊆ (e i).source := by
      rintro z ⟨t, rfl⟩
      change h (Icc.convexComb (time n) (time (n + 1)) t) ∈ (e i).source
      exact hi ⟨Icc.le_convexComb hab t, Icc.convexComb_le hab t⟩
    exact (arcJoinedIn_of_range_subset_chart
      (affineSubpath h (time n) (time (n + 1))) (e i) hsource).mono
        (affineSubpath_range_subset h (time n) (time (n + 1)))
  have hreach (n : ℕ) : ArcJoinedIn (range h) (h (time 0)) (h (time n)) := by
    induction n with
    | zero => exact ArcJoinedIn.refl _ _
    | succ n ih => exact ih.trans (hstep n)
  simpa only [hzero, hN N le_rfl, h.source, h.target] using hreach N

/-- Distinct endpoints of an original path with real local charts are joined
by a continuous injective path contained in its original image. -/
theorem exists_injective_path_in_range (h : Path x y) (hne : x ≠ y)
    (hcharts : ∀ z ∈ range h, ∃ e : OpenPartialHomeomorph X ℝ, z ∈ e.source) :
    ∃ p : Path x y, Injective p ∧ range p ⊆ range h :=
  (arcJoinedIn_range_of_real_charts h hcharts).resolve_left hne

end JainFirst.Topology.CompactPathArcs
