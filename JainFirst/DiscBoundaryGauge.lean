module

public import JainFirst.DiscSobolev
import all JainFirst.DiscSobolev
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Gauge transport of the disc boundary problem

A complex-linear gauge on the closed disc carries the trace subspace to the image trace
subspace. The weak product rule gives the zeroth-order coefficient A⁻¹ (∂̄ A) in the
transported Cauchy–Riemann operator.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private abbrev ClosedDisc := closedBall (0 : ℂ) 1

private theorem memLp_coefficient {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : ContinuousOn f ClosedDisc) (p : ℝ≥0∞) : MemLp f p discMeasure :=
  hf.memLp_restrict_of_subset_isCompact (isCompact_closedBall _ _) disc.isOpen.measurableSet
    ball_subset_closedBall p

private def coefficient {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : ContinuousOn f ClosedDisc) : DiscLp F ∞ :=
  (memLp_coefficient hf ∞).toLp f

private theorem coefficient_ae {F : Type*} [NormedAddCommGroup F] {f : ℂ → F}
    (hf : ContinuousOn f ClosedDisc) : coefficient hf =ᵐ[discMeasure] f :=
  (memLp_coefficient hf ∞).coeFn_toLp

private def mulLpL {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : ℂ → F →L[ℝ] G}
    (hA : ContinuousOn A ClosedDisc) : DiscLp F q →L[ℝ] DiscLp G q :=
  Lp.operatorMultiplication q (coefficient hA)

private theorem mulLpL_ae {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : ℂ → F →L[ℝ] G}
    (hA : ContinuousOn A ClosedDisc) (u : DiscLp F q) :
    mulLpL hA u =ᵐ[discMeasure] fun z ↦ A z (u z) := by
  filter_upwards [Lp.operatorMultiplication_ae (coefficient hA) u, coefficient_ae hA]
    with z hz hAeq
  simpa only [mulLpL, hAeq] using hz

private abbrev EndC := E →L[ℂ] E

private def evalR : (EndC (E := E)) →L[ℝ] E →L[ℝ] E :=
  ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ

private abbrev dGauge (A : ℂ → EndC (E := E)) := fderivWithin ℝ A ClosedDisc

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem continuousOn_dGauge {A : ℂ → EndC (E := E)}
    (hA : ContDiffOn ℝ 1 A ClosedDisc) : ContinuousOn (dGauge A) ClosedDisc :=
  hA.continuousOn_fderivWithin (uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall 0 one_ne_zero]
    exact ⟨0, mem_ball_self zero_lt_one⟩)) le_rfl

omit [FiniteDimensional ℝ E] in
private theorem weak_product (hq : 2 < q) {A : ℂ → EndC (E := E)}
    (hA : ContDiffOn ℝ 1 A ClosedDisc) (u : DiscW1p E q) :
    HasWeakFDerivOn volume disc (fun z ↦ A z (valueL u z))
      (fun z ↦ evalR.precompL ℂ (dGauge A z) (valueL u z) +
        evalR.precompR ℂ (A z) (derivativeL u z)) := by
  have hweak : HasWeakFDerivOn volume disc A (dGauge A) := by
    refine (hA.mono ball_subset_closedBall).hasWeakFDerivOn_fderiv.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem disc.isOpen.measurableSet] with z hz
    exact (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz)
      ball_subset_closedBall)).symm
  have hq₂ : (2 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq.le
  have hi := ENNReal.inv_le_inv.2 hq₂
  have hh := (add_le_add hi hi).trans_eq ENNReal.inv_two_add_inv_two
  exact hweak.bilin_of_memLp evalR ENNReal.coe_ne_top ENNReal.coe_ne_top
    ENNReal.coe_ne_top ENNReal.coe_ne_top hh hh hh (hasWeakFDerivOn u)
    (fun K _ hK ↦ (memLp_coefficient hA.continuousOn q).mono_measure
      (Measure.restrict_mono_set _ hK))
    (fun K _ hK ↦ (memLp_coefficient (continuousOn_dGauge hA) q).mono_measure
      (Measure.restrict_mono_set _ hK))
    (fun K _ hK ↦ (Lp.memLp (valueL u)).mono_measure (Measure.restrict_mono_set _ hK))
    (fun K _ hK ↦ (Lp.memLp (derivativeL u)).mono_measure (Measure.restrict_mono_set _ hK))

private def gaugeValueL {A : ℂ → EndC (E := E)} (hA : ContDiffOn ℝ 1 A ClosedDisc) :
    DiscW1p E q →L[ℝ] DiscLp E q :=
  (mulLpL (q := q) (A := fun z ↦ evalR (A z))
    (evalR.continuous.comp_continuousOn hA.continuousOn)).comp valueL

private def derivativeActionL :
    (ℂ →L[ℝ] EndC (E := E)) →L[ℝ] E →L[ℝ] (ℂ →L[ℝ] E) :=
  evalR.precompL ℂ

private def fieldActionL :
    (EndC (E := E)) →L[ℝ] (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] E) :=
  evalR.precompR ℂ

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem continuousOn_gaugeDerivCoeff {A : ℂ → EndC (E := E)}
    (hA : ContDiffOn ℝ 1 A ClosedDisc) :
    ContinuousOn (fun z ↦ derivativeActionL (dGauge A z)) ClosedDisc :=
  (derivativeActionL (E := E)).continuous.comp_continuousOn' (continuousOn_dGauge hA)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem continuousOn_gaugeMainCoeff {A : ℂ → EndC (E := E)}
    (hA : ContDiffOn ℝ 1 A ClosedDisc) :
    ContinuousOn (fun z ↦ fieldActionL (A z)) ClosedDisc :=
  (fieldActionL (E := E)).continuous.comp_continuousOn' hA.continuousOn

private def gaugeDerivativeL {A : ℂ → EndC (E := E)} (hA : ContDiffOn ℝ 1 A ClosedDisc) :
    DiscW1p E q →L[ℝ] DiscLp (ℂ →L[ℝ] E) q :=
  (mulLpL (q := q) (continuousOn_gaugeDerivCoeff hA)).comp valueL +
    (mulLpL (q := q) (continuousOn_gaugeMainCoeff hA)).comp derivativeL

omit [FiniteDimensional ℝ E] in
private theorem gaugeValueL_ae {A : ℂ → EndC (E := E)} (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (u : DiscW1p E q) : gaugeValueL hA u =ᵐ[discMeasure] fun z ↦ A z (valueL u z) :=
  mulLpL_ae _ _

omit [FiniteDimensional ℝ E] in
private theorem gaugeDerivativeL_ae {A : ℂ → EndC (E := E)} (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (u : DiscW1p E q) : gaugeDerivativeL hA u =ᵐ[discMeasure]
      fun z ↦ derivativeActionL (dGauge A z) (valueL u z) +
        fieldActionL (A z) (derivativeL u z) := by
  exact (Lp.coeFn_add _ _).trans ((mulLpL_ae (continuousOn_gaugeDerivCoeff hA) (valueL u)).add
    (mulLpL_ae (continuousOn_gaugeMainCoeff hA) (derivativeL u)))

/-- Pointwise multiplication of a disc Sobolev field by a C¹ complex-linear coefficient. -/
def gaugeW1pL (hq : 2 < q) {A : ℂ → E →L[ℂ] E}
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) :
    DiscW1p E q →L[ℝ] DiscW1p E q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (DiscLp E q) (DiscLp (ℂ →L[ℝ] E) q)
  refine ((e.symm : _ →L[ℝ] _).comp ((gaugeValueL hA).prod (gaugeDerivativeL hA))).codRestrict
    _ fun u ↦ ?_
  have hw := ((weak_product hq hA u).congr_ae (gaugeValueL_ae hA u).symm).congr_ae_deriv
    (gaugeDerivativeL_ae hA u).symm
  apply (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn (mu := volume) (Omega := disc)
    (ContinuousLinearMap.id ℝ (DiscLp E q)) _).2
  simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, ContinuousLinearMap.id_apply] using hw

omit [FiniteDimensional ℝ E] in
/-- Multiplication acts pointwise on the underlying Lᵖ class. -/
theorem valueL_gaugeW1pL_ae (hq : 2 < q) {A : ℂ → E →L[ℂ] E}
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) (u : DiscW1p E q) :
    valueL (gaugeW1pL hq hA u) =ᵐ[discMeasure] fun z ↦ A z (valueL u z) := by
  have h : valueL (gaugeW1pL hq hA u) = gaugeValueL hA u := by
    rw [valueL, WeakDerivStep.prevL_apply, WeakDerivStep.prev_coe]
    simp only [gaugeW1pL, ContinuousLinearMap.coe_codRestrict_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst]
  rw [h]
  exact gaugeValueL_ae hA u

/-- Multiplication acts pointwise on the continuous representative, including its trace. -/
theorem representativeL_gaugeW1pL (hq : 2 < q) {A : ℂ → E →L[ℂ] E}
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) (u : DiscW1p E q)
    (z : closedBall (0 : ℂ) 1) :
    representativeL hq (gaugeW1pL hq hA u) z = A z (representativeL hq u z) := by
  obtain ⟨v, hv, huv, hrep⟩ := exists_continuousOn_representative hq u
  rw [hrep]
  exact representativeL_eq_of_ae_eq hq _ (hA.continuousOn.clm_apply hv)
    ((valueL_gaugeW1pL_ae hq hA u).trans (huv.mono fun _ h ↦ congrArg _ h)) _

private abbrev dbarGauge (A : ℂ → EndC (E := E)) (z : ℂ) : EndC (E := E) :=
  conjWirtingerPartL (dGauge A z)

omit [FiniteDimensional ℝ E] in
private theorem dbarL_gaugeW1pL_ae (hq : 2 < q) {A : ℂ → EndC (E := E)}
    (hA : ContDiffOn ℝ 1 A ClosedDisc) (u : DiscW1p E q) :
    dbarL (gaugeW1pL hq hA u) =ᵐ[discMeasure]
      fun z ↦ dbarGauge A z (valueL u z) + A z (dbarL u z) := by
  have hw := ((weak_product hq hA u).congr_ae
    (valueL_gaugeW1pL_ae hq hA u).symm).hasWeakConjWirtingerDerivOn
  filter_upwards [(hasWeakConjWirtingerDerivOn _).ae_eq hw,
    (hasWeakConjWirtingerDerivOn u).ae_eq (hasWeakFDerivOn u).hasWeakConjWirtingerDerivOn]
    with z hz hu
  rw [hz, hu]
  simp only [dbarGauge, conjWirtingerPartL, smul_apply, add_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, evalR,
    ContinuousLinearMap.coe_restrict_scalarsL', ContinuousLinearMap.coe_restrictScalars',
    map_add, map_smul, smul_add]
  abel

variable {ι : Type*} {b : ι → Circle} {Λ₁ Λ₂ : ι → Submodule ℝ E}
  {A : ℂ → E →L[ℂ] E}

private def boundaryGaugeL (hq : 2 < q) (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (hmap : ∀ t, Λ₂ t = (Λ₁ t).map ((A (b t)).restrictScalars ℝ).toLinearMap) :
    boundarySubmodule hq b Λ₁ →L[ℝ] boundarySubmodule hq b Λ₂ :=
  ((gaugeW1pL hq hA).comp (boundarySubmodule hq b Λ₁).subtypeL).codRestrict _ fun u ↦ by
    apply (mem_boundarySubmodule hq b Λ₂).2
    intro t
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, representativeL_gaugeW1pL,
      hmap t]
    exact Submodule.mem_map_of_mem ((mem_boundarySubmodule hq b Λ₁).1 u.2 t)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem inverse_boundary_map (hInv : ∀ z ∈ ClosedDisc, (A z).IsInvertible)
    (hmap : ∀ t, Λ₂ t = (Λ₁ t).map ((A (b t)).restrictScalars ℝ).toLinearMap) (t : ι) :
    Λ₁ t = (Λ₂ t).map ((A (b t)).inverse.restrictScalars ℝ).toLinearMap := by
  rw [hmap t, ← Submodule.map_comp]
  have hi := (hInv (b t) (circleInclusion (b t)).2).inverse_apply_self
  convert (Submodule.map_id (Λ₁ t)).symm using 2
  ext x
  exact hi x

omit [FiniteDimensional ℝ E] in
private theorem gaugeW1pL_leftInverse (hq : 2 < q)
    (hA : ContDiffOn ℝ 1 A ClosedDisc) {B : ℂ → EndC (E := E)}
    (hB : ContDiffOn ℝ 1 B ClosedDisc) (hBA : ∀ z ∈ ClosedDisc, ∀ v, B z (A z v) = v)
    (u : DiscW1p E q) : gaugeW1pL hq hB (gaugeW1pL hq hA u) = u := by
  apply valueL_injective
  apply Lp.ext
  filter_upwards [valueL_gaugeW1pL_ae hq hB (gaugeW1pL hq hA u),
    valueL_gaugeW1pL_ae hq hA u, ae_restrict_mem disc.isOpen.measurableSet] with z hz hzu hzd
  rw [hz, hzu, hBA z (ball_subset_closedBall hzd)]

private def boundaryGaugeEquiv (hq : 2 < q) (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (hInv : ∀ z ∈ ClosedDisc, (A z).IsInvertible)
    (hmap : ∀ t, Λ₂ t = (Λ₁ t).map ((A (b t)).restrictScalars ℝ).toLinearMap) :
    boundarySubmodule hq b Λ₁ ≃L[ℝ] boundarySubmodule hq b Λ₂ :=
  ContinuousLinearEquiv.equivOfInverse' (boundaryGaugeL hq hA hmap)
    (boundaryGaugeL hq (hA.clm_inverse hInv) (inverse_boundary_map hInv hmap))
    (ContinuousLinearMap.ext fun u ↦ Subtype.ext
      (gaugeW1pL_leftInverse hq (hA.clm_inverse hInv) hA
        (fun z hz ↦ (hInv z hz).self_apply_inverse) u.1))
    (ContinuousLinearMap.ext fun u ↦ Subtype.ext
      (gaugeW1pL_leftInverse hq hA (hA.clm_inverse hInv)
        (fun z hz ↦ (hInv z hz).inverse_apply_self) u.1))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem mulLpL_leftInverse {B : ℂ → EndC (E := E)}
    (hA : ContinuousOn (fun z ↦ evalR (A z)) ClosedDisc)
    (hB : ContinuousOn (fun z ↦ evalR (B z)) ClosedDisc)
    (hBA : ∀ z ∈ ClosedDisc, ∀ v, B z (A z v) = v) (u : DiscLp E q) :
    mulLpL hB (mulLpL hA u) = u := by
  apply Lp.ext
  filter_upwards [mulLpL_ae hB (mulLpL hA u), mulLpL_ae hA u,
    ae_restrict_mem disc.isOpen.measurableSet] with z hz hzu hzd
  rw [hz, hzu]
  exact hBA z (ball_subset_closedBall hzd) _

private def lpGaugeEquiv (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (hInv : ∀ z ∈ ClosedDisc, (A z).IsInvertible) : DiscLp E q ≃L[ℝ] DiscLp E q := by
  let h := evalR.continuous.comp_continuousOn hA.continuousOn
  let h' := evalR.continuous.comp_continuousOn (hA.clm_inverse hInv).continuousOn
  exact ContinuousLinearEquiv.equivOfInverse' (mulLpL h) (mulLpL h')
    (ContinuousLinearMap.ext (mulLpL_leftInverse h' h
      (fun z hz ↦ (hInv z hz).self_apply_inverse)))
    (ContinuousLinearMap.ext (mulLpL_leftInverse h h'
      (fun z hz ↦ (hInv z hz).inverse_apply_self)))

private def gaugeZeroOrder (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (hInv : ∀ z ∈ ClosedDisc, (A z).IsInvertible) : DiscLp (E →L[ℝ] E) ∞ :=
  coefficient (f := fun z ↦ evalR ((A z).inverse.comp (dbarGauge A z)))
    (evalR.continuous.comp_continuousOn ((hA.clm_inverse hInv).continuousOn.clm_comp
      (conjWirtingerPartL.continuous.comp_continuousOn (continuousOn_dGauge hA))))

omit [FiniteDimensional ℝ E] in
private theorem gaugeZeroOrder_ae (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (hInv : ∀ z ∈ ClosedDisc, (A z).IsInvertible) :
    gaugeZeroOrder hA hInv =ᵐ[discMeasure] fun z ↦ evalR ((A z).inverse.comp (dbarGauge A z)) :=
  coefficient_ae _

private theorem gauge_commutes (hq : 2 < q) (hA : ContDiffOn ℝ 1 A ClosedDisc)
    (hInv : ∀ z ∈ ClosedDisc, (A z).IsInvertible)
    (hmap : ∀ t, Λ₂ t = (Λ₁ t).map ((A (b t)).restrictScalars ℝ).toLinearMap) :
    (lpGaugeEquiv (q := q) hA hInv).toContinuousLinearMap.comp
        (boundaryDbarAddL hq b Λ₁ (gaugeZeroOrder hA hInv)) =
      (boundaryDbarL hq b Λ₂).comp
        (boundaryGaugeEquiv hq hA hInv hmap).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  let h := evalR.continuous.comp_continuousOn hA.continuousOn
  change mulLpL h (boundaryDbarAddL hq b Λ₁ (gaugeZeroOrder hA hInv) u) =
    dbarL (gaugeW1pL hq hA u.1)
  apply Lp.ext
  filter_upwards [mulLpL_ae h (boundaryDbarAddL hq b Λ₁ (gaugeZeroOrder hA hInv) u),
    boundaryDbarAddL_ae hq b Λ₁ (gaugeZeroOrder hA hInv) u,
    gaugeZeroOrder_ae hA hInv,
    dbarL_gaugeW1pL_ae hq hA u.1, ae_restrict_mem disc.isOpen.measurableSet]
    with z hl hr hc hd hz
  rw [hl, hr, hd]
  rw [hc]
  change A z (dbarL u.1 z + (A z).inverse (dbarGauge A z (valueL u.1 z))) = _
  rw [map_add, (hInv z (ball_subset_closedBall hz)).self_apply_inverse, add_comm]

/-- An invertible C¹ disc gauge preserves Fredholmness and the index of the boundary operator. -/
theorem isFredholm_index_boundaryDbarL_of_gauge (hq : 2 < q)
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1))
    (hInv : ∀ z ∈ closedBall 0 1, (A z).IsInvertible)
    (hmap : ∀ t, Λ₂ t = (Λ₁ t).map ((A (b t)).restrictScalars ℝ).toLinearMap)
    (hFred : (boundaryDbarL hq b Λ₁).IsFredholm) :
    (boundaryDbarL hq b Λ₂).IsFredholm ∧
      (boundaryDbarL hq b Λ₂).index = (boundaryDbarL hq b Λ₁).index := by
  let e := boundaryGaugeEquiv hq hA hInv hmap
  let e' := lpGaugeEquiv (q := q) hA hInv
  let T := boundaryDbarAddL hq b Λ₁ (gaugeZeroOrder hA hInv)
  let S := boundaryDbarL hq b Λ₂
  have hc : e'.toContinuousLinearMap.comp T = S.comp e.toContinuousLinearMap :=
    gauge_commutes hq hA hInv hmap
  obtain ⟨hT, hi⟩ := isFredholm_index_boundaryDbarAddL hq b Λ₁ (gaugeZeroOrder hA hInv) hFred
  have hS := (ContinuousLinearMap.isFredholm_iff_of_comp_eq e e' hc).1 hT
  have hL : (e'.toContinuousLinearMap.comp T).index = T.index := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      e'.toLinearEquiv.index_eq_zero, zero_add] using e'.isFredholm.index_comp hT
  have hR : (S.comp e.toContinuousLinearMap).index = S.index := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      e.toLinearEquiv.index_eq_zero, add_zero] using hS.index_comp e.isFredholm
  exact ⟨hS, hR.symm.trans ((congrArg ContinuousLinearMap.index hc).symm.trans (hL.trans hi))⟩

end JainFirst.DiscSobolev
