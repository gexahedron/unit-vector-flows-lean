module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.Reassociate
public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restricting joint solution charts

The subspace topology on the physical carrier is the one used for
countable extraction. Restrict a chart to any set of geometric times,
including a closed half-line. On an overlap, pass through the same
native point, including its whole map and both parameters.
-/

@[expose] public noncomputable section

open Set
namespace JainFirst.Unconditional.RelativeHomotopyChartCover

set_option autoImplicit false

variable {State Target Param Maps : Type*}
  [TopologicalSpace State] [TopologicalSpace Param] [Zero Target]
  {Ψ : State × (ℝ × Param) → Target}
  {W : Set (State × (ℝ × Param))}
  {read : State × (ℝ × Param) → Maps}

/-- Use a joint homeomorphism on an open subset of parameter/map space
directly in the original chart interface, with its exact source domain. -/
theorem exists_originalZeroChart_of_open_map_space [TopologicalSpace Maps]
    {native : (ℝ × Param) × Maps → Prop} {O : Set ((ℝ × Param) × Maps)}
    (hW : IsOpen W) (hO : IsOpen O)
    (e : {x : State × (ℝ × Param) // x ∈ W ∧ Ψ x = 0} ≃ₜ
      {y : (ℝ × Param) × Maps // y ∈ O ∧ native y})
    (he : ∀ x, (e x).val = (x.val.2,read x.val)) :
    ∃ C : OriginalZeroChart (Native := {y // native y})
        (fun z ↦ z.val.1.1) (fun z ↦ z.val.1.2) (fun z ↦ z.val.2) Ψ read W,
      C.nativeDomain = Subtype.val ⁻¹' O := by
  let a : {y : (ℝ × Param) × Maps // y ∈ O ∧ native y} ≃ₜ
      {z : {y // native y} // z.val ∈ O} :=
    { toFun := fun y ↦ ⟨⟨y.val,y.property.2⟩,y.property.1⟩
      invFun := fun z ↦ ⟨z.val.val,z.property,z.val.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨⟨hW,Subtype.val ⁻¹' O,hO.preimage continuous_subtype_val,e.trans a,
    ?_,?_,?_⟩,rfl⟩
  · exact fun q ↦ congrArg (fun y ↦ y.1.1) (he q)
  · exact fun q ↦ congrArg (fun y ↦ y.1.2) (he q)
  · exact fun q ↦ congrArg Prod.snd (he q)

namespace OriginalZeroChart

variable {Native : Type*} [TopologicalSpace Native]
  {time : Native → ℝ} {param : Native → Param} {physical : Native → Maps}
  (C : OriginalZeroChart time param physical Ψ read W)

/-- Restrict either side by the same condition on the neck. -/
theorem restrictTime (T : Set ℝ) :
    ∃ e : {x : {x // x ∈ W ∧ Ψ x = 0} // x.val.2.1 ∈ T} ≃ₜ
        {z : {z // z ∈ C.nativeDomain} // time z.val ∈ T},
      ∀ x, (e x).val = C.zeroHomeomorph x.val := by
  refine ⟨C.zeroHomeomorph.subtype ?_,fun _ ↦ rfl⟩
  intro x
  rw [C.time_readout x]

/-- The state spaces and the section maps may differ. The transition on
the overlap is a homeomorphism, also after restriction to any common
subset of the native carrier. In particular it fixes time, parameter and map. -/
theorem overlap
    {State' Target' : Type*} [TopologicalSpace State'] [Zero Target']
    {Ψ' : State' × (ℝ × Param) → Target'}
    {read' : State' × (ℝ × Param) → Maps}
    {W' : Set (State' × (ℝ × Param))}
    (D : OriginalZeroChart time param physical Ψ' read' W') (F : Set Native) :
    ∃ t : {x : {x // x ∈ W ∧ Ψ x = 0} //
        (C.zeroHomeomorph x).val ∈ D.nativeDomain ∩ F} ≃ₜ
      {y : {y // y ∈ W' ∧ Ψ' y = 0} //
        (D.zeroHomeomorph y).val ∈ C.nativeDomain ∩ F},
      ∀ x, (D.zeroHomeomorph (t x).val).val = (C.zeroHomeomorph x.val).val := by
  let a := C.zeroHomeomorph.subtype
    (p := fun x ↦ (C.zeroHomeomorph x).val ∈ D.nativeDomain ∩ F)
    (q := fun z ↦ z.val ∈ D.nativeDomain ∩ F) (fun _ ↦ Iff.rfl)
  let b := D.zeroHomeomorph.subtype
    (p := fun x ↦ (D.zeroHomeomorph x).val ∈ C.nativeDomain ∩ F)
    (q := fun z ↦ z.val ∈ C.nativeDomain ∩ F) (fun _ ↦ Iff.rfl)
  let r : {z : {z // z ∈ C.nativeDomain} // z.val ∈ D.nativeDomain ∩ F} ≃ₜ
      {z : {z // z ∈ D.nativeDomain} // z.val ∈ C.nativeDomain ∩ F} :=
    { toFun := fun z ↦ ⟨⟨z.val.val,z.property.1⟩,z.val.property,z.property.2⟩
      invFun := fun z ↦ ⟨⟨z.val.val,z.property.1⟩,z.val.property,z.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  refine ⟨(a.trans r).trans b.symm,fun x ↦ ?_⟩
  exact congrArg (fun z ↦ z.val.val) (b.apply_symm_apply (r (a x)))

end OriginalZeroChart
end JainFirst.Unconditional.RelativeHomotopyChartCover
