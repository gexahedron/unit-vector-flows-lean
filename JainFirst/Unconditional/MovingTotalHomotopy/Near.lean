module
public import JainFirst.Unconditional.MovingTotalHomotopy.Real
public import JainFirst.Unconditional.MovingTotalHomotopy.Restrict

public import JainFirst.Unconditional.MovingEndInverse.LocalIsolation
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
public import JainFirst.Topology.ProperRay
public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic

/-! Coordinate transport and openness on the original solution subspace. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology TopologicalSpace
open scoped ContDiff Topology

namespace JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart

open JainFirst.Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X P Y Z M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
  {time : Z → ℝ} {param : Z → P} {readout : Z → M}
  {F : X × (ℝ × P) → Y} {R : X × (ℝ × P) → M} {N : Set (X × (ℝ × P))}
  (C : OriginalZeroChart time param readout F R N)



variable [CompleteSpace X] [CompleteSpace Y]


theorem real_near_point (c : P) (z : NativeAt param c)
    (q : {q // q ∈ N ∧ F q = 0}) (hq : (C.zeroHomeomorph q).val = z.val)
    (hs : ContDiffOn ℝ ∞ F N)
    (h : let D := fderiv ℝ (fixedEquation F c) (q.val.1,q.val.2.1)
         D.IsFredholm ∧ Surjective D ∧ D.index = 1) :
    (∃ e : OpenPartialHomeomorph (NativeAt param c) ℝ, z ∈ e.source ∧ e z = 0) ∧
    ∀ᶠ y in 𝓝 z, ∃ p : {p // p ∈ N ∧ F p = 0}, (C.zeroHomeomorph p).val = y.val ∧
      (fderiv ℝ (fixedEquation F c) (p.val.1,p.val.2.1)).index = 1 := by
  have hc : q.val.2.2 = c := by rw [← C.parameter_readout,hq]; exact z.property
  have he : fixedInclusion c (q.val.1,q.val.2.1) = q.val :=
    Prod.ext rfl (Prod.ext rfl hc.symm)
  let x : restrictedDomain F N c :=
    ⟨⟨(q.val.1,q.val.2.1),by rw [he]; exact q.property.2⟩,
      show fixedInclusion c (q.val.1,q.val.2.1) ∈ N by rw [he]; exact q.property.1⟩
  have hx : liftAt x = q := Subtype.ext he
  have heq : (C.restrictChart c x).val = z := by
    refine Subtype.ext ?_
    change (C.zeroHomeomorph (liftAt x)).val = z.val
    rw [hx,hq]
  obtain ⟨he₀,hp⟩ := C.real_fibre_coordinate c x hs h
  rw [heq] at he₀ hp
  refine ⟨he₀,?_⟩
  filter_upwards [hp] with y hy
  obtain ⟨p,hp',hk⟩ := hy
  exact ⟨liftAt p,congrArg Subtype.val hp',hk⟩

theorem real_open_locus {A : Set Z}
    (h : ∀ z ∈ A, (∃ e : OpenPartialHomeomorph Z ℝ, z ∈ e.source ∧ e z = 0) ∧
      ∀ᶠ y in 𝓝 z, y ∈ A) :
    JainFirst.Topology.ProperRay.LocallyReal A := by
  have hA := (isOpen_iff_mem_nhds.mpr fun z hz ↦ (h z hz).2 : IsOpen A)
  intro z
  obtain ⟨e,he,_⟩ := (h z.val z.property).1
  let U : Set A := Subtype.val ⁻¹' e.source
  have hu : IsOpen U := e.open_source.preimage continuous_subtype_val
  let i (p : U) : e.source := ⟨p.val.val,p.property⟩
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.of_comp i e.open_source.isOpenEmbedding_subtypeVal
      (hA.isOpenEmbedding_subtypeVal.comp hu.isOpenEmbedding_subtypeVal)
  exact ⟨U,hu,he,e.source.domRestrict e ∘ i,e.isOpenEmbedding_restrict.comp hi⟩

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
