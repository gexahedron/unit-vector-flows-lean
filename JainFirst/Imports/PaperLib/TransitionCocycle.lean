/-
Adapted from Google DeepMind's formal-papers (Apache-2.0), revision
642cfe616ff9cac7357068d0bb3f4043ef4a7be6:
  PaperLib/Logic/Equiv/PartialEquiv.lean, TripleCocycle
  PaperLib/Topology/Homeomorph/OpenPartialHomeomorph/Gluing.lean, TripleCocycle
Changes: retain only the transition-domain lemmas, use a project namespace,
and depend only on Mathlib. See blueprint/evidence/formal-papers-reuse.md.
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Exact domains for three transitions between the same supplied charts.
The middle chart cannot be cancelled outside its source. -/

public section

open Set

namespace JainFirst.PaperLib

section PartialEquiv

open PartialEquiv

variable {A B C D : Type*}

theorem partialEquiv_transition_source (e₁ : PartialEquiv A B) (e₂ : PartialEquiv A C)
    (e₃ : PartialEquiv A D) :
    ((e₁.symm.trans e₂).trans (e₂.symm.trans e₃)).source =
      (e₁.symm.trans e₃).source ∩ e₁.symm ⁻¹' e₂.source := by
  ext y
  simp only [trans_source, symm_source, Set.mem_inter_iff, Set.mem_preimage, coe_trans,
    Function.comp_apply]
  constructor
  · rintro ⟨⟨hy₁, hy₂⟩, _, hy₃⟩
    rw [e₂.left_inv hy₂] at hy₃
    exact ⟨⟨hy₁, hy₃⟩, hy₂⟩
  · rintro ⟨⟨hy₁, hy₃⟩, hy₂⟩
    refine ⟨⟨hy₁, hy₂⟩, e₂.map_source hy₂, ?_⟩
    rwa [e₂.left_inv hy₂]

theorem partialEquiv_transition_restr_image (e₁ : PartialEquiv A B)
    (e₂ : PartialEquiv A C) (e₃ : PartialEquiv A D) :
    (e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source)) =
      (e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source) := by
  refine PartialEquiv.ext (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
  rw [restr_source, restr_source, e₁.image_source_inter_eq', trans_source, symm_source]
  ext y
  simp only [Set.mem_inter_iff]
  tauto

theorem partialEquiv_transition_cocycle (e₁ : PartialEquiv A B) (e₂ : PartialEquiv A C)
    (e₃ : PartialEquiv A D) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restr (e₁.symm ⁻¹' e₂.source) := by
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [partialEquiv_transition_source, restr_source]
  · rw [partialEquiv_transition_source] at hy
    simp only [coe_trans, restr_coe, Function.comp_apply, e₂.left_inv hy.2]

theorem partialEquiv_transition_cocycle_image (e₁ : PartialEquiv A B)
    (e₂ : PartialEquiv A C) (e₃ : PartialEquiv A D) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restr (e₁ '' (e₁.source ∩ e₂.source)) := by
  rw [partialEquiv_transition_restr_image]
  exact partialEquiv_transition_cocycle e₁ e₂ e₃

theorem partialEquiv_transition_cocycle_of_overlap {e₁ : PartialEquiv A B}
    {e₂ : PartialEquiv A C} {e₃ : PartialEquiv A D}
    (h : e₁.source ∩ e₃.source ⊆ e₂.source) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈ e₁.symm.trans e₃ := by
  have hsub : (e₁.symm.trans e₃).source ⊆ e₁.symm ⁻¹' e₂.source := fun y hy ↦
    h ⟨e₁.map_target hy.1, hy.2⟩
  simpa only [restr_eq_of_source_subset hsub] using
    partialEquiv_transition_cocycle e₁ e₂ e₃

end PartialEquiv

section OpenPartialHomeomorph

variable {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace D]

/-- Composed transitions retain the middle chart's domain. -/
theorem transition_source (e₁ : OpenPartialHomeomorph A B)
    (e₂ : OpenPartialHomeomorph A C) (e₃ : OpenPartialHomeomorph A D) :
    ((e₁.symm.trans e₂).trans (e₂.symm.trans e₃)).source =
      (e₁.symm.trans e₃).source ∩ e₁.symm ⁻¹' e₂.source :=
  partialEquiv_transition_source e₁.toPartialEquiv e₂.toPartialEquiv e₃.toPartialEquiv

/-- The cocycle law holds as source equivalence after this exact open restriction. -/
theorem transition_cocycle (e₁ : OpenPartialHomeomorph A B)
    (e₂ : OpenPartialHomeomorph A C) (e₃ : OpenPartialHomeomorph A D) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈
      (e₁.symm.trans e₃).restrOpen (e₁ '' (e₁.source ∩ e₂.source))
        (e₁.isOpen_image_source_inter e₂.open_source) :=
  partialEquiv_transition_cocycle_image e₁.toPartialEquiv e₂.toPartialEquiv e₃.toPartialEquiv

/-- The restriction can be removed only with the stated overlap inclusion. -/
theorem transition_cocycle_of_overlap {e₁ : OpenPartialHomeomorph A B}
    {e₂ : OpenPartialHomeomorph A C} {e₃ : OpenPartialHomeomorph A D}
    (h : e₁.source ∩ e₃.source ⊆ e₂.source) :
    (e₁.symm.trans e₂).trans (e₂.symm.trans e₃) ≈ e₁.symm.trans e₃ :=
  partialEquiv_transition_cocycle_of_overlap h

end OpenPartialHomeomorph

end JainFirst.PaperLib
