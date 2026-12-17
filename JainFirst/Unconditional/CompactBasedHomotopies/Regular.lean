module
public import JainFirst.Unconditional.Polygon.Chart.CentreLocalization
public import JainFirst.Unconditional.MovingTotalHomotopy.Real
public import JainFirst.Unconditional.MovingTotalHomotopy.Restrict

public import JainFirst.Unconditional.MovingEndInverse.LocalIsolation
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
public import JainFirst.Topology.ProperRay
public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic

/-! Regularity persists on the original chart with the perturbation parameter frozen. -/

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



theorem regular_near_point (c : P) (z : NativeAt param c)
    (q : {q // q ∈ N ∧ F q = 0}) (hq : (C.zeroHomeomorph q).val = z.val)
    (hs : ContDiffOn ℝ ∞ F N) {k : ℤ}
    (h : let D := fderiv ℝ (fixedEquation F c) (q.val.1,q.val.2.1)
         D.IsFredholm ∧ Surjective D ∧ D.index = k) :
    ∀ᶠ y in 𝓝 z, C.RegularAt k y.val := by
  let f := fixedEquation F c
  let U := fixedInclusion c ⁻¹' N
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
  have hi : ContDiff ℝ ∞ (fixedInclusion (X := X) c) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have ho : IsOpen U := C.sourceDomain_open.preimage hi.continuous
  have hf : ContDiffOn ℝ ∞ f U := hs.comp hi.contDiffOn (fun _ hz ↦ hz)
  have hd : ContinuousAt (fderiv ℝ f) x.val.val :=
    (hf.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds x.property)
  have hg : ContinuousAt (fun p : restrictedDomain F N c ↦ p.val.val) x :=
    (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hp : ∀ᶠ p : restrictedDomain F N c in 𝓝 x,
      let D := fderiv ℝ f p.val.val
      D.IsFredholm ∧ D.index = k ∧ Surjective D := by
    filter_upwards [hg.eventually (hd.eventually h.1.eventually_isFredholm_and_index_eq),
      hg.eventually (hd.eventually (JainFirst.Unconditional.Polygon.Chart.eventually_surjective
        h.2.1))] with p h₁ h₂
    exact ⟨h₁.1,h₁.2.trans h.2.2,h₂⟩
  rw [← heq]
  filter_upwards [(C.restrictedEmbedding c).isOpenMap.image_mem_nhds hp] with y hy
  obtain ⟨p,hp',rfl⟩ := hy
  let v := liftAt p
  refine ⟨v,rfl,C.time_readout v,C.parameter_readout v,C.map_readout v,?_⟩
  change let D := fderiv ℝ (fixedEquation F (param (C.zeroHomeomorph v).val))
            (p.val.val.1,time (C.zeroHomeomorph v).val)
         D.IsFredholm ∧ D.index = k ∧ Surjective D
  rw [C.time_readout,C.parameter_readout]
  exact hp'

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
