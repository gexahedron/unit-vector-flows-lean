module

public import JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all Mathlib.Topology.Path

/-! Product reference caps use the actual chosen factor caps at the
same physical chord. Their square maps project exactly. -/

public noncomputable section

open Set
open scoped unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]

/-- The continuous coordinate map on the same product target. -/
@[expose] def selfChordCoordinate (i : ι) : C((∀ j, X j), X i) :=
  ⟨fun x ↦ x i, continuous_apply i⟩

variable (L : ∀ i, Set (X i)) (γ : C(ChordInterval, (∀ i, X i)))
  (hStart : γ 0 ∈ Set.pi Set.univ L) (hFinish : γ 1 ∈ Set.pi Set.univ L)
  (cap : ∀ i, SelfChordReferenceCap (L i) ((selfChordCoordinate i).comp γ)
    (hStart i (Set.mem_univ i)) (hFinish i (Set.mem_univ i)))

/-- Assemble the chosen homotopies coordinatewise with the same time,
reference brane edge, and physical chord endpoint constraints. -/
@[expose] def SelfChordReferenceCap.pi : SelfChordReferenceCap (Set.pi Set.univ L) γ hStart hFinish := by
  let p : Path (⟨γ 0,hStart⟩ : Set.pi Set.univ L) ⟨γ 1,hFinish⟩ :=
    { toFun := fun t ↦ ⟨fun i ↦ (cap i).trace t, fun i _ ↦ ((cap i).trace t).property⟩
      continuous_toFun := (continuous_pi (fun i ↦ continuous_subtype_val.comp (cap i).trace.continuous)).subtype_mk _
      source' := Subtype.ext (funext (fun i ↦ congrArg Subtype.val (cap i).trace.source))
      target' := Subtype.ext (funext (fun i ↦ congrArg Subtype.val (cap i).trace.target)) }
  refine ⟨p, {
    toHomotopy := {
      toFun := fun z i ↦ (cap i).map z
      continuous_toFun := continuous_pi (fun i ↦ (cap i).map.continuous)
      map_zero_left := fun t ↦ funext (fun i ↦ (cap i).map_left t)
      map_one_left := fun t ↦ funext (fun i ↦ (cap i).map_right t) }
    prop' := by
      intro s t ht
      have ht' : t = 0 ∨ t = 1 := by simpa only [mem_insert_iff,mem_singleton_iff] using ht
      rcases ht' with rfl | rfl
      · exact (funext (fun i ↦ (cap i).map_lower s)).trans (p.map continuous_subtype_val).source.symm
      · exact (funext (fun i ↦ (cap i).map_upper s)).trans (p.map continuous_subtype_val).target.symm }⟩

/-- The cap retains each chosen factor map exactly. -/
theorem SelfChordReferenceCap.pi_map (i : ι) :
    (selfChordCoordinate i).comp (SelfChordReferenceCap.pi L γ hStart hFinish cap).map =
      (cap i).map := by
  apply ContinuousMap.ext
  intro z
  rfl

section Binary

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  (L₁ : Set M) (L₂ : Set N) (g : C(ChordInterval, M × N))
  (h₀ : g 0 ∈ L₁ ×ˢ L₂) (h₁ : g 1 ∈ L₁ ×ˢ L₂)
  (r₁ : SelfChordReferenceCap L₁ (ContinuousMap.fst.comp g) h₀.1 h₁.1)
  (r₂ : SelfChordReferenceCap L₂ (ContinuousMap.snd.comp g) h₀.2 h₁.2)

/-- The binary version for the actual split-pair product chart. -/
@[expose] def SelfChordReferenceCap.prod : SelfChordReferenceCap (L₁ ×ˢ L₂) g h₀ h₁ := by
  let p : Path (⟨g 0,h₀⟩ : L₁ ×ˢ L₂) ⟨g 1,h₁⟩ :=
    { toFun := fun t ↦ ⟨(r₁.trace t,r₂.trace t), ⟨(r₁.trace t).property,(r₂.trace t).property⟩⟩
      continuous_toFun := ((continuous_subtype_val.comp r₁.trace.continuous).prodMk
        (continuous_subtype_val.comp r₂.trace.continuous)).subtype_mk _
      source' := Subtype.ext (Prod.ext (congrArg Subtype.val r₁.trace.source)
        (congrArg Subtype.val r₂.trace.source))
      target' := Subtype.ext (Prod.ext (congrArg Subtype.val r₁.trace.target)
        (congrArg Subtype.val r₂.trace.target)) }
  refine ⟨p, {
    toHomotopy := {
      toFun := fun z ↦ (r₁.map z,r₂.map z)
      continuous_toFun := r₁.map.continuous.prodMk r₂.map.continuous
      map_zero_left := fun t ↦ Prod.ext (r₁.map_left t) (r₂.map_left t)
      map_one_left := fun t ↦ Prod.ext (r₁.map_right t) (r₂.map_right t) }
    prop' := by
      intro s t ht
      have ht' : t = 0 ∨ t = 1 := by simpa only [mem_insert_iff,mem_singleton_iff] using ht
      rcases ht' with rfl | rfl
      · exact (Prod.ext (r₁.map_lower s) (r₂.map_lower s)).trans
          (p.map continuous_subtype_val).source.symm
      · exact (Prod.ext (r₁.map_upper s) (r₂.map_upper s)).trans
          (p.map continuous_subtype_val).target.symm }⟩

theorem SelfChordReferenceCap.prod_map_fst :
    ContinuousMap.fst.comp (SelfChordReferenceCap.prod L₁ L₂ g h₀ h₁ r₁ r₂).map =
      r₁.map := by
  apply ContinuousMap.ext
  intro z
  rfl

theorem SelfChordReferenceCap.prod_map_snd :
    ContinuousMap.snd.comp (SelfChordReferenceCap.prod L₁ L₂ g h₀ h₁ r₁ r₂).map =
      r₂.map := by
  apply ContinuousMap.ext
  intro z
  rfl

end Binary
end JainFirst.Floer
