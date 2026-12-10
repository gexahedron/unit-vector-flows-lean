module

public import JainFirst.Analysis.NativeCurveLocalFullness
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.Path

/-! Real-coordinate openness of an injective compact arc, and the separation
used to keep a connected escaping tail out of its preceding compact arc. -/

public noncomputable section

open Function Set Topology
open scoped unitInterval

namespace JainFirst.Topology.ProperRay

set_option autoImplicit false

variable {Y : Type*} [TopologicalSpace Y]

/-- The open real neighbourhood format of the original compact-path theorem. -/
@[expose] def LocallyReal (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ y : Y, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
    ∃ φ : W → ℝ, IsOpenEmbedding φ

theorem exists_realChart (hloc : LocallyReal Y) (y : Y) :
    ∃ e : OpenPartialHomeomorph Y ℝ, y ∈ e.source := by
  obtain ⟨W, hW, hyW, φ, hφ⟩ := hloc y
  let : Nonempty W := ⟨⟨y, hyW⟩⟩
  let eW : OpenPartialHomeomorph W Y :=
    hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : W → Y)
  let eφ : OpenPartialHomeomorph W ℝ := hφ.toOpenPartialHomeomorph φ
  refine ⟨eW.symm.trans eφ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  constructor
  · simpa only [eW, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] using
      (show y ∈ range (Subtype.val : W → Y) from ⟨⟨y, hyW⟩, rfl⟩)
  · simp only [eφ, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
      Set.preimage_univ, Set.mem_univ]

private theorem interior_image_eq {a b : Y} (p : Path a b) (hp : Injective p) :
    p.extend '' Ioo (0 : ℝ) 1 = range p \ ({a, b} : Set Y) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    let u : unitInterval := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
    have hpu : p.extend t = p u := p.extend_apply ⟨ht.1.le, ht.2.le⟩
    refine ⟨⟨u, hpu.symm⟩, ?_⟩
    intro h
    rw [hpu] at h
    rcases Set.mem_insert_iff.mp h with h | h
    · have hu : u = 0 := hp (h.trans p.source.symm)
      exact (ne_of_gt ht.1) (congrArg Subtype.val hu)
    · have hu : u = 1 := hp ((Set.mem_singleton_iff.mp h).trans p.target.symm)
      exact (ne_of_lt ht.2) (congrArg Subtype.val hu)
  · rintro ⟨⟨u, rfl⟩, h⟩
    have h₀ : (0 : ℝ) < u.val := by
      refine lt_of_le_of_ne u.property.1 ?_
      intro heq
      have hu : u = 0 := Subtype.ext heq.symm
      exact h (Set.mem_insert_iff.mpr (Or.inl (hu.symm ▸ p.source)))
    have h₁ : u.val < (1 : ℝ) := by
      refine lt_of_le_of_ne u.property.2 ?_
      intro heq
      have hu : u = 1 := Subtype.ext heq
      exact h (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (hu.symm ▸ p.target))))
    exact ⟨u.val, ⟨h₀, h₁⟩, p.extend_extends' u⟩

/-- The range of the open parameter interval is open in the original target. -/
theorem isOpen_arc_interior (hloc : LocallyReal Y) {a b : Y}
    (p : Path a b) (hp : Injective p) :
    IsOpen (range p \ ({a, b} : Set Y)) := by
  rw [← interior_image_eq p hp]
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨t, ht, rfl⟩
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hinj : InjOn p.extend (Ioo (0 : ℝ) 1) := by
    intro s hs v hv h
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
    rw [p.extend_apply hs', p.extend_apply hv'] at h
    exact congrArg Subtype.val (hp h)
  obtain ⟨e, he⟩ := exists_realChart hloc (p.extend t)
  exact JainFirst.Analysis.NativeCurveLocalFullness.image_mem_nhds_of_realCoordinate
    hI p.continuous_extend.continuousOn hinj e he hI

/-- A preconnected set avoiding both endpoints and containing a point outside
an injective compact arc stays entirely outside the arc. -/
theorem subset_arc_compl_of_avoids_endpoints [T2Space Y] (hloc : LocallyReal Y)
    {a b : Y} (p : Path a b) (hp : Injective p) {S : Set Y}
    (hS : IsPreconnected S) (ha : a ∉ S) (hb : b ∉ S)
    (hout : (S ∩ (range p)ᶜ).Nonempty) :
    S ⊆ (range p)ᶜ := by
  have hclosed : IsClosed (range p) := (isCompact_range p.continuous).isClosed
  refine IsPreconnected.subset_left_of_subset_union hclosed.isOpen_compl
    (isOpen_arc_interior hloc p hp) ?_ ?_ hout hS
  · exact disjoint_left.2 (fun _ h₁ h₂ ↦ h₁ h₂.1)
  · intro y hy
    by_cases hyr : y ∈ range p
    · refine Or.inr ⟨hyr, ?_⟩
      intro hyab
      rcases Set.mem_insert_iff.mp hyab with h | h
      · exact ha (h ▸ hy)
      · exact hb ((Set.mem_singleton_iff.mp h) ▸ hy)
    · exact Or.inl hyr

end JainFirst.Topology.ProperRay

/-- info: 'JainFirst.Topology.ProperRay.isOpen_arc_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.isOpen_arc_interior

/-- info: 'JainFirst.Topology.ProperRay.subset_arc_compl_of_avoids_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.subset_arc_compl_of_avoids_endpoints
