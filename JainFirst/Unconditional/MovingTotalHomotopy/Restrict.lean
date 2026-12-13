module

public import JainFirst.Unconditional.MovingEndInverse.LocalIsolation
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
public import JainFirst.Topology.ProperRay
public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic

/-! Fix the external perturbation while leaving the time coordinate free in the original zero chart. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology TopologicalSpace
open scoped ContDiff Topology

namespace JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart

open JainFirst.Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X P Y Z M : Type}
  [NormedAddCommGroup X]
  [NormedAddCommGroup P]
  [NormedAddCommGroup Y] [TopologicalSpace Z]
  {time : Z → ℝ} {param : Z → P} {readout : Z → M}
  {F : X × (ℝ × P) → Y} {R : X × (ℝ × P) → M} {N : Set (X × (ℝ × P))}
  (C : OriginalZeroChart time param readout F R N)


abbrev NativeAt (param : Z → P) (c : P) := {z : Z // param z = c}

def fixedInclusion (c : P) (x : X × ℝ) : X × (ℝ × P) := (x.1,x.2,c)

abbrev restrictedZeros (F : X × (ℝ × P) → Y) (c : P) :=
  {x : X × ℝ // F (fixedInclusion c x) = 0}

abbrev restrictedDomain (F : X × (ℝ × P) → Y) (N : Set (X × (ℝ × P))) (c : P) :=
  {x : restrictedZeros F c // fixedInclusion c x.val ∈ N}

abbrev nativeAtDomain (c : P) := {z : NativeAt param c // z.val ∈ C.nativeDomain}

def liftAt {c : P} (x : restrictedDomain F N c) : {q // q ∈ N ∧ F q = 0} :=
  ⟨fixedInclusion c x.val.val, x.property, x.val.property⟩

def restrictForward {c : P} (x : restrictedDomain F N c) : C.nativeAtDomain c :=
  ⟨⟨(C.zeroHomeomorph (liftAt x)).val,C.parameter_readout _⟩,
    (C.zeroHomeomorph (liftAt x)).property⟩

theorem frozen_parameter {c : P} (z : C.nativeAtDomain c) :
    (C.zeroHomeomorph.symm ⟨z.val.val,z.property⟩).val.2.2 = c := by
  rw [← C.parameter_readout,C.zeroHomeomorph.apply_symm_apply]
  exact z.val.property

def restrictBack {c : P} (z : C.nativeAtDomain c) : restrictedDomain F N c :=
  let q := C.zeroHomeomorph.symm ⟨z.val.val,z.property⟩
  let x := (q.val.1,q.val.2.1)
  have he : fixedInclusion c x = q.val := Prod.ext rfl (Prod.ext rfl (C.frozen_parameter z).symm)
  ⟨⟨x,by rw [he]; exact q.property.2⟩,show fixedInclusion c x ∈ N by rw [he]; exact q.property.1⟩

def restrictChart (c : P) : restrictedDomain F N c ≃ₜ C.nativeAtDomain c where
  toFun := C.restrictForward
  invFun := C.restrictBack
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    change ((C.zeroHomeomorph.symm (C.zeroHomeomorph (liftAt x))).val.1,
      (C.zeroHomeomorph.symm (C.zeroHomeomorph (liftAt x))).val.2.1) = _
    rw [C.zeroHomeomorph.symm_apply_apply]
    rfl
  right_inv z := by
    have hh : liftAt (C.restrictBack z) = C.zeroHomeomorph.symm ⟨z.val.val,z.property⟩ :=
      Subtype.ext (Prod.ext rfl (Prod.ext rfl (C.frozen_parameter z).symm))
    refine Subtype.ext (Subtype.ext ?_)
    change (C.zeroHomeomorph (liftAt (C.restrictBack z))).val = _
    rw [hh,C.zeroHomeomorph.apply_symm_apply]
  continuous_toFun := by
    have h : Continuous (liftAt (F := F) (N := N) (c := c)) := by
      have g := continuous_subtype_val.comp
        (continuous_subtype_val (p := fun x : restrictedZeros F c ↦ fixedInclusion c x.val ∈ N))
      exact (g.fst.prodMk (g.snd.prodMk continuous_const)).subtype_mk _
    exact ((continuous_subtype_val.comp (C.zeroHomeomorph.continuous.comp h)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun z : C.nativeAtDomain c ↦
        (⟨z.val.val,z.property⟩ : C.nativeDomain)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have g := continuous_subtype_val.comp (C.zeroHomeomorph.symm.continuous.comp h)
    exact ((g.fst.prodMk g.snd.fst).subtype_mk _).subtype_mk _

theorem restrictedEmbedding (c : P) :
    IsOpenEmbedding (fun x : restrictedDomain F N c ↦ (C.restrictChart c x).val) :=
  (C.nativeDomain_open.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal.comp
    (C.restrictChart c).isOpenEmbedding

include C in
theorem restrictedDomain_open (c : P) :
    IsOpen {x : restrictedZeros F c | fixedInclusion c x.val ∈ N} :=
  C.sourceDomain_open.preimage
    (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.prodMk continuous_const))

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
