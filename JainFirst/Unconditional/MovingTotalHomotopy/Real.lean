module
public import JainFirst.Unconditional.MovingTotalHomotopy.Restrict

public import JainFirst.Unconditional.MovingEndInverse.LocalIsolation
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
public import JainFirst.Topology.ProperRay
public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic

/-! The index-one derivative on the fixed perturbation slice gives the actual native interval. -/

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

def fixedEquation (F : X × (ℝ × P) → Y) (c : P) (x : X × ℝ) :=
  F (fixedInclusion c x)

theorem real_fibre_coordinate (c : P) (q : restrictedDomain F N c)
    (hs : ContDiffOn ℝ ∞ F N)
    (h : let D := fderiv ℝ (fixedEquation F c) q.val.val
         D.IsFredholm ∧ Surjective D ∧ D.index = 1) :
    (∃ e : OpenPartialHomeomorph (NativeAt param c) ℝ,
      (C.restrictChart c q).val ∈ e.source ∧ e (C.restrictChart c q).val = 0) ∧
    ∀ᶠ z in 𝓝 (C.restrictChart c q).val, ∃ p : restrictedDomain F N c,
      (C.restrictChart c p).val = z ∧ (fderiv ℝ (fixedEquation F c) p.val.val).index = 1 := by
  let f := fixedEquation F c
  let x := q.val.val
  let U := fixedInclusion c ⁻¹' N
  let D := fderiv ℝ f x
  have hi : ContDiff ℝ ∞ (fixedInclusion (X := X) c) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have ho : IsOpen U := C.sourceDomain_open.preimage hi.continuous
  have hx : x ∈ U := q.property
  have hf : ContDiffOn ℝ ∞ f U := hs.comp hi.contDiffOn (fun _ hz ↦ hz)
  have hD : HasFDerivAt f D x :=
    ((hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hDim : Module.finrank ℝ D.ker = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq D h.2.1).2 h.2.2
  obtain ⟨model⟩ := exists_implicitCurveData f D x q.val.property U ho hx hf hD h.1 h.2.1 hDim
  let B := restrictedDomain F N c
  let lift : B → restrictedZeros F c := Subtype.val
  let physical : B → NativeAt param c := fun p ↦ (C.restrictChart c p).val
  have hLift : IsOpenEmbedding lift := (C.restrictedDomain_open c).isOpenEmbedding_subtypeVal
  have hPhysical : IsOpenEmbedding physical := C.restrictedEmbedding c
  constructor
  · let : Nonempty B := ⟨q⟩
    let L := hLift.toOpenPartialHomeomorph lift
    let A := hPhysical.toOpenPartialHomeomorph physical
    let e := A.symm.trans (L.trans model.chart)
    have hLs (p : B) : p ∈ L.source := by simp [L]
    have hAs (p : B) : p ∈ A.source := by simp [A]
    have hL (p : B) : L p = lift p := by simp [L]
    have hA (p : B) : A p = physical p := by simp [A]
    refine ⟨e,?_,?_⟩
    · change physical q ∈ e.source
      rw [← hA]
      change A q ∈ A.target ∧ A.symm (A q) ∈ (L.trans model.chart).source
      rw [A.left_inv (hAs q)]
      refine ⟨A.map_source (hAs q),hLs q,?_⟩
      change L q ∈ model.chart.source
      rw [hL]
      exact model.center_mem
    · change model.chart (L (A.symm (physical q))) = 0
      rw [← hA q,A.left_inv (hAs q),hL]
      exact model.center_zero
  have hc : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen ho (by simp)).continuousAt (ho.mem_nhds hx)
  have hp : ∀ᶠ p : B in 𝓝 q, (fderiv ℝ f p.val.val).index = 1 := by
    have hg : ContinuousAt (fun p : B ↦ p.val.val) q :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    filter_upwards [hg.eventually (hc.eventually h.1.eventually_isFredholm_and_index_eq)] with p h'
    exact h'.2.trans h.2.2
  have him := hPhysical.isOpenMap.image_mem_nhds hp
  filter_upwards [him] with z hz
  obtain ⟨p,hp',hz⟩ := hz
  exact ⟨p,hz,hp'⟩

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
