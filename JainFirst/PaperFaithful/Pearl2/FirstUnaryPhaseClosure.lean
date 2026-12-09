module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseArcs
public import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The compact interval charts for each physical phase sector

The closure keeps the two connected sectors separate. Each sector has
its own collision point at angle zero and its own antipodal point at
angle pi. The interior map is the real sector angle inclusion.
-/

public noncomputable section

open Filter Function Set Topology
open scoped Fact.Manifold Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false

abbrev ClosedPhaseArc := Icc (0 : ℝ) Real.pi

/-- The compact one-manifold consisting of the two closed phase sectors. -/
abbrev ClosedPhaseArcs := ClosedPhaseArc ⊕ ClosedPhaseArc

local instance : Fact ((0 : ℝ) < Real.pi) := ⟨Real.pi_pos⟩

private abbrev OpenPhaseArc := Ioo (0 : ℝ) Real.pi

private def splitOpenArcs : OpenPhaseArcs ≃ₜ OpenPhaseArc ⊕ OpenPhaseArc where
  toEquiv :=
    ⟨fun a ↦ if a.1 then .inl a.2 else .inr a.2,
      Sum.elim (fun a ↦ (true, a)) (fun a ↦ (false, a)),
      by rintro ⟨b, t⟩; cases b <;> rfl,
      by intro s; cases s <;> rfl⟩
  continuous_toFun := by
    have hP : IsClopen ((Prod.fst : OpenPhaseArcs → Bool) ⁻¹' {true}) :=
      (isClopen_discrete {true}).preimage continuous_fst
    refine (continuous_inl.comp continuous_snd).if (p := fun a : OpenPhaseArcs ↦ a.1 = true) ?_
      (continuous_inr.comp continuous_snd)
    intro a ha
    change a ∈ frontier ((Prod.fst : OpenPhaseArcs → Bool) ⁻¹' {true}) at ha
    rw [frontier, hP.1.closure_eq, hP.2.interior_eq, sdiff_self] at ha
    exact ha.elim
  continuous_invFun := continuous_sumElim.2
    ⟨continuous_const.prodMk continuous_id, continuous_const.prodMk continuous_id⟩

private def includeArc (t : OpenPhaseArc) : ClosedPhaseArc :=
  ⟨t.val, Ioo_subset_Icc_self t.property⟩

private theorem includeArc_range : Set.range includeArc =
    (Subtype.val : ClosedPhaseArc → ℝ) ⁻¹' Ioo 0 Real.pi := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact t.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

private theorem includeArc_open : IsOpenEmbedding includeArc := by
  have hc : Continuous includeArc := continuous_subtype_val.subtype_mk (fun t ↦ Ioo_subset_Icc_self t.property)
  have he : IsEmbedding includeArc := IsEmbedding.of_comp hc continuous_subtype_val IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  rw [includeArc_range]
  exact isOpen_Ioo.preimage continuous_subtype_val

private theorem includeArc_dense : DenseRange includeArc := by
  intro t
  apply closure_subtype.2
  have hRange : Subtype.val '' Set.range includeArc = Ioo (0 : ℝ) Real.pi := by
    rw [← Set.range_comp]
    exact Subtype.range_coe
  rw [hRange, closure_Ioo Real.pi_pos.ne]
  exact t.property

/-- The actual open-sector coordinates in the two compact interval charts. -/
def includePhaseArcs : OpenPhaseArcs → ClosedPhaseArcs :=
  Sum.map includeArc includeArc ∘ splitOpenArcs

theorem includePhaseArcs_open : IsOpenEmbedding includePhaseArcs := by
  have hMap : IsOpenEmbedding (Sum.map includeArc includeArc) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap
      (includeArc_open.continuous.sumMap includeArc_open.continuous)
      (includeArc_open.injective.sumMap includeArc_open.injective)
      (includeArc_open.isOpenMap.sumMap includeArc_open.isOpenMap)
  exact hMap.comp splitOpenArcs.isOpenEmbedding

theorem includePhaseArcs_dense : DenseRange includePhaseArcs := by
  have hR : Set.range includePhaseArcs = Set.range (Sum.map includeArc includeArc) := by
    unfold includePhaseArcs
    rw [Set.range_comp, splitOpenArcs.surjective.range_eq, Set.image_univ]
  intro p
  rw [hR]
  cases p with
  | inl a =>
    have hImage : Sum.inl a ∈ closure ((Sum.inl : ClosedPhaseArc → ClosedPhaseArcs) '' Set.range includeArc) :=
      image_closure_subset_closure_image continuous_inl ⟨a, includeArc_dense a, rfl⟩
    refine closure_mono ?_ hImage
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Sum.inl t, rfl⟩
  | inr a =>
    have hImage : Sum.inr a ∈ closure ((Sum.inr : ClosedPhaseArc → ClosedPhaseArcs) '' Set.range includeArc) :=
      image_closure_subset_closure_image continuous_inr ⟨a, includeArc_dense a, rfl⟩
    refine closure_mono ?_ hImage
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Sum.inr t, rfl⟩

/-- The endpoints remember the sector and whether the source angle is antipodal. -/
def closedPhaseEnd (upper antipodal : Bool) : ClosedPhaseArcs :=
  let t : ClosedPhaseArc := if antipodal then ⊤ else ⊥
  if upper then .inl t else .inr t

/-- The actual manifold boundary consists of exactly the two collisions and
the two antipodal endpoints of the closed interval charts. -/
theorem closedPhaseArcs_boundary :
    (𝓡∂ 1).boundary ClosedPhaseArcs = range (fun p : Bool × Bool ↦ closedPhaseEnd p.1 p.2) := by
  rw [ModelWithCorners.boundary_disjointUnion, boundary_Icc]
  ext z
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · rcases (show t = ⊥ ∨ t = ⊤ from by simpa using ht) with rfl | rfl
      · exact ⟨(true, false), rfl⟩
      · exact ⟨(true, true), rfl⟩
    · rcases (show t = ⊥ ∨ t = ⊤ from by simpa using ht) with rfl | rfl
      · exact ⟨(false, false), rfl⟩
      · exact ⟨(false, true), rfl⟩
  · rintro ⟨⟨upper, antipodal⟩, rfl⟩
    cases upper <;> cases antipodal <;> simp [closedPhaseEnd]

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
