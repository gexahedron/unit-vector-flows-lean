module

public import JainFirst.DiscRotatingFredholm
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The split rotating boundary problem

In the coordinate model of a finite split boundary condition, the Sobolev spaces and operator
are finite products of the scalar ones. The kernel and cokernel are computed componentwise.
Coordinate projections give continuous linear equivalences with the vector-valued weak
Sobolev domain and codomain, transferring the Fredholm and surjectivity conclusions.
-/

public noncomputable section

open MeasureTheory Module TauCeti
open scoped BigOperators ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {ι : Type*} [Fintype ι]

/-- The Cauchy–Riemann operator for a split boundary condition in its scalar coordinates. -/
def splitRotatingDbarL (hp : 2 < p) (k : ι → ℤ) :
    (∀ i, RotatingW1p hp (k i)) →L[ℝ] (ι → DiscLp ℂ p) :=
  ContinuousLinearMap.pi fun i ↦ (rotatingDbarL hp (k i)).comp (ContinuousLinearMap.proj i)

private def splitKernelEquiv (hp : 2 < p) (k : ι → ℤ) :
    LinearMap.ker (splitRotatingDbarL hp k).toLinearMap ≃ₗ[ℝ]
      (∀ i, LinearMap.ker (rotatingDbarL hp (k i)).toLinearMap) where
  toFun u i := ⟨u.1 i, congrFun (LinearMap.mem_ker.1 u.2) i⟩
  invFun u := ⟨fun i ↦ (u i).1, LinearMap.mem_ker.2 (funext fun i ↦ LinearMap.mem_ker.1 (u i).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev scalarRange (hp : 2 < p) (k : ℤ) := LinearMap.range (rotatingDbarL hp k).toLinearMap

private def splitCokernelEquiv (hp : 2 < p) (k : ι → ℤ) :
    ((ι → DiscLp ℂ p) ⧸ LinearMap.range (splitRotatingDbarL hp k).toLinearMap) ≃ₗ[ℝ]
      (∀ i, DiscLp ℂ p ⧸ scalarRange hp (k i)) := by
  let T : (ι → DiscLp ℂ p) →ₗ[ℝ] (∀ i, DiscLp ℂ p ⧸ scalarRange hp (k i)) :=
    LinearMap.pi fun i ↦ (scalarRange hp (k i)).mkQ.comp (LinearMap.proj i)
  have hT : Function.Surjective T := by
    intro f
    choose v hv using fun i ↦ Submodule.Quotient.mk_surjective (scalarRange hp (k i)) (f i)
    exact ⟨v, funext hv⟩
  have he : LinearMap.ker T = LinearMap.range (splitRotatingDbarL hp k).toLinearMap := by
    ext f
    change T f = 0 ↔ ∃ u : (∀ i, RotatingW1p hp (k i)), splitRotatingDbarL hp k u = f
    constructor
    · intro hf
      have hm (i : ι) : f i ∈ scalarRange hp (k i) :=
        (Submodule.Quotient.mk_eq_zero (scalarRange hp (k i))).1 (congrFun hf i)
      choose u hu using hm
      exact ⟨u, funext hu⟩
    · rintro ⟨u, rfl⟩
      exact funext fun i ↦ (Submodule.Quotient.mk_eq_zero (scalarRange hp (k i))).2 ⟨u i, rfl⟩
  exact (Submodule.quotEquivOfEq _ _ he.symm).trans (T.quotKerEquivOfSurjective hT)

omit [Fintype ι] in
/-- The split model is onto when every partial index is at least `-1`. -/
theorem splitRotatingDbarL_surjective (hp : 2 < p) (k : ι → ℤ) (hk : ∀ i, -1 ≤ k i) :
    Function.Surjective (splitRotatingDbarL hp k) := by
  intro f
  choose u hu using fun i ↦ rotatingDbarL_surjective hp (hk i) (f i)
  exact ⟨u, funext hu⟩

private theorem finrank_real_pi (V : ι → Type*) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] :
    finrank ℝ (∀ i, V i) = ∑ i, finrank ℝ (V i) := by
  let _ : ∀ i, Module.Free ℝ (V i) := fun i ↦ Module.Free.of_divisionRing ℝ (V i)
  exact Module.finrank_pi_fintype ℝ

set_option maxHeartbeats 650000 in
/-- The split model is Fredholm and has index `n + ∑ i, k i`. -/
theorem splitRotatingDbarL_isFredholm_index (hp : 2 < p) (k : ι → ℤ) :
    (splitRotatingDbarL hp k).IsFredholm ∧
      (splitRotatingDbarL hp k).index = Fintype.card ι + ∑ i, k i := by
  let _ : ∀ i : ι, FiniteDimensional ℝ (LinearMap.ker (rotatingDbarL hp (k i)).toLinearMap) :=
    fun i ↦ finiteDimensional_rotatingDbarKernel hp (k i)
  let _ : ∀ i : ι, FiniteDimensional ℝ (DiscLp ℂ p ⧸ scalarRange hp (k i)) :=
    fun i ↦ (rotatingDbarL_isFredholm hp (k i)).1.finite_coker
  have hker : FiniteDimensional ℝ (LinearMap.ker (splitRotatingDbarL hp k).toLinearMap) :=
    Module.Finite.equiv (splitKernelEquiv hp k).symm
  have hcoker : FiniteDimensional ℝ
      ((ι → DiscLp ℂ p) ⧸ LinearMap.range (splitRotatingDbarL hp k).toLinearMap) :=
    Module.Finite.equiv (splitCokernelEquiv hp k).symm
  refine ⟨ContinuousLinearMap.IsFredholm.of_finite_ker_coker (splitRotatingDbarL hp k)
    hker hcoker, ?_⟩
  have hK : finrank ℝ (LinearMap.ker (splitRotatingDbarL hp k).toLinearMap) =
      ∑ i, finrank ℝ (LinearMap.ker (rotatingDbarL hp (k i)).toLinearMap) :=
    (splitKernelEquiv hp k).finrank_eq.trans
      (finrank_real_pi fun i ↦ LinearMap.ker (rotatingDbarL hp (k i)).toLinearMap)
  have hC : finrank ℝ ((ι → DiscLp ℂ p) ⧸ LinearMap.range (splitRotatingDbarL hp k).toLinearMap) =
      ∑ i, finrank ℝ (DiscLp ℂ p ⧸ scalarRange hp (k i)) :=
    (splitCokernelEquiv hp k).finrank_eq.trans
      (finrank_real_pi fun i ↦ DiscLp ℂ p ⧸ scalarRange hp (k i))
  calc
    _ = ∑ i, (rotatingDbarL hp (k i)).index := by
      rw [ContinuousLinearMap.index_eq_finrank_sub, hK, hC]
      simp only [ContinuousLinearMap.index_eq_finrank_sub, Nat.cast_sum, Finset.sum_sub_distrib]
    _ = _ := by simp [index_rotatingDbarL, Finset.sum_add_distrib]

section Native

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

private def postcomposeW1pL (L : E →L[ℝ] F) : DiscW1p E p →L[ℝ] DiscW1p F p := by
  let V := (L.compLpL p discMeasure).comp (valueL (p := p))
  let M := (ContinuousLinearMap.compL ℝ ℂ E F) L
  let D := (M.compLpL p discMeasure).comp (derivativeL (p := p))
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (DiscLp F p) (DiscLp (ℂ →L[ℝ] F) p)
  refine ((e.symm : _ →L[ℝ] _).comp (V.prod D)).codRestrict _ fun u ↦ ?_
  have hw : HasWeakFDerivOn volume disc (V u) (D u) :=
    (((hasWeakFDerivOn u).clm_comp L).congr_ae
      (L.coeFn_compLpL (valueL u)).symm).congr_ae_deriv
        (M.coeFn_compLpL (derivativeL u)).symm
  apply (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn (mu := volume) (Omega := disc)
    (ContinuousLinearMap.id ℝ (DiscLp F p)) _).2
  simpa only [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
    WithLp.toLp_fst, WithLp.toLp_snd, ContinuousLinearMap.id_apply] using hw

private theorem valueL_postcomposeW1pL (L : E →L[ℝ] F) (u : DiscW1p E p) :
    valueL (postcomposeW1pL L u) = L.compLpL p discMeasure (valueL u) := by
  rw [valueL, WeakDerivStep.prevL_apply, WeakDerivStep.prev_coe]
  simp only [postcomposeW1pL, ContinuousLinearMap.coe_codRestrict_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.toLp_fst]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private theorem representative_postcomposeW1pL (hp : 2 < p) (L : E →L[ℝ] F)
    (u : DiscW1p E p) (z : Metric.closedBall (0 : ℂ) 1) :
    representativeL hp (postcomposeW1pL L u) z = L (representativeL hp u z) := by
  obtain ⟨v, hv, huv, hrep⟩ := exists_continuousOn_representative hp u
  have hae : valueL (postcomposeW1pL L u) =ᵐ[discMeasure] fun x ↦ L (v x) := by
    rw [valueL_postcomposeW1pL]
    exact (L.coeFn_compLpL _).trans (huv.mono fun _ h ↦ congrArg L h)
  rw [representativeL_eq_of_ae_eq hp _ (L.continuous.comp_continuousOn hv) hae, hrep]
  rfl

private theorem representativeL_injective (hp : 2 < p) :
    Function.Injective (representativeL (E := E) hp) := by
  intro u v he
  apply valueL_injective
  apply Lp.ext
  filter_upwards [representativeL_ae hp u, representativeL_ae hp v,
    ae_restrict_mem disc.isOpen.measurableSet] with z hz hz' hzD
  exact (hz hzD).symm.trans ((congrArg (fun f : C(Metric.closedBall (0 : ℂ) 1, E) ↦
    f ⟨z, Metric.ball_subset_closedBall hzD⟩) he).trans (hz' hzD))

end Native

/-- The direct sum of the rotating real lines in the usual complex coordinates. -/
@[expose]
def splitRotatingPlanes (k : ι → ℤ) (z : Circle) : Submodule ℝ (ι → ℂ) :=
  Submodule.pi Set.univ fun i ↦ rotatingLine (k i) z

/-- The weak operator with the split boundary condition on the vector-valued Sobolev graph. -/
def splitBoundaryDbarL (hp : 2 < p) (k : ι → ℤ) :
    boundarySubmodule hp id (splitRotatingPlanes k) →L[ℝ] DiscLp (ι → ℂ) p :=
  boundaryDbarL hp id (splitRotatingPlanes k)

private abbrev coord (i : ι) : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i

private def lpCoordinatesL : DiscLp (ι → ℂ) p →L[ℝ] (ι → DiscLp ℂ p) :=
  ContinuousLinearMap.pi fun i ↦ ((coord i).restrictScalars ℝ).compLpL p discMeasure

private theorem lpCoordinatesL_injective :
    Function.Injective (lpCoordinatesL (p := p) (ι := ι)) := by
  intro f g he
  apply Lp.ext
  have h (i : ι) : (fun z ↦ f z i) =ᵐ[discMeasure] (fun z ↦ g z i) := by
    have h' := congrFun he i
    change ((coord i).restrictScalars ℝ).compLpL p discMeasure f =
      ((coord i).restrictScalars ℝ).compLpL p discMeasure g at h'
    have hf := ((coord i).restrictScalars ℝ).coeFn_compLpL f
    rw [h'] at hf
    exact hf.symm.trans (((coord i).restrictScalars ℝ).coeFn_compLpL g)
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact funext hz

private theorem lpCoordinatesL_surjective :
    Function.Surjective (lpCoordinatesL (p := p) (ι := ι)) := by
  intro f
  let v (z : ℂ) (i : ι) := f i z
  have hv : MemLp v p discMeasure := MemLp.of_eval fun i ↦ Lp.memLp (f i)
  refine ⟨hv.toLp v, funext fun i ↦ Lp.ext ?_⟩
  exact (((coord i).restrictScalars ℝ).coeFn_compLpL (hv.toLp v)).trans <|
    hv.coeFn_toLp.mono fun z hz ↦ congrFun hz i

private def lpCoordinatesEquiv : DiscLp (ι → ℂ) p ≃L[ℝ] (ι → DiscLp ℂ p) :=
  ContinuousLinearEquiv.ofBijective lpCoordinatesL
    (LinearMap.ker_eq_bot.2 lpCoordinatesL_injective)
    (LinearMap.range_eq_top.2 lpCoordinatesL_surjective)

private def domainCoordinatesL (hp : 2 < p) (k : ι → ℤ) :
    boundarySubmodule hp id (splitRotatingPlanes k) →L[ℝ] (∀ i, RotatingW1p hp (k i)) :=
  ContinuousLinearMap.pi fun i ↦
    ((postcomposeW1pL ((coord i).restrictScalars ℝ)).comp
      (boundarySubmodule hp id (splitRotatingPlanes k)).subtypeL).codRestrict _ fun u ↦ by
    apply (mem_boundarySubmodule hp id (rotatingLine (k i))).2
    intro z
    change representativeL hp (postcomposeW1pL ((coord i).restrictScalars ℝ) u.1)
      (circleInclusion z) ∈ _
    rw [representative_postcomposeW1pL]
    exact Submodule.mem_pi.1 ((mem_boundarySubmodule hp id (splitRotatingPlanes k)).1 u.2 z)
      i (Set.mem_univ i)

private theorem domainCoordinatesL_injective (hp : 2 < p) (k : ι → ℤ) :
    Function.Injective (domainCoordinatesL hp k) := by
  intro u v he
  apply Subtype.ext
  apply valueL_injective
  apply lpCoordinatesL_injective
  funext i
  have he' := congrArg (fun w : RotatingW1p hp (k i) ↦ valueL w.1) (congrFun he i)
  change valueL (postcomposeW1pL ((coord i).restrictScalars ℝ) u.1) =
    valueL (postcomposeW1pL ((coord i).restrictScalars ℝ) v.1) at he'
  change ((coord i).restrictScalars ℝ).compLpL p discMeasure (valueL u.1) =
    ((coord i).restrictScalars ℝ).compLpL p discMeasure (valueL v.1)
  simpa only [valueL_postcomposeW1pL] using he'

private theorem domainCoordinatesL_surjective (hp : 2 < p) (k : ι → ℤ) :
    Function.Surjective (domainCoordinatesL hp k) := by
  classical
  intro u
  let j (i : ι) : ℂ →L[ℝ] (ι → ℂ) := ContinuousLinearMap.single ℝ (fun _ ↦ ℂ) i
  let w := ∑ i, postcomposeW1pL (j i) (u i).1
  have hrep (z : Metric.closedBall (0 : ℂ) 1) (i : ι) :
      representativeL hp w z i = representativeL hp (u i).1 z := by
    simp [w, map_sum, representative_postcomposeW1pL, j, Pi.single_apply]
  have hb : w ∈ boundarySubmodule hp id (splitRotatingPlanes k) := by
    apply (mem_boundarySubmodule hp id (splitRotatingPlanes k)).2
    intro z
    apply Submodule.mem_pi.2
    intro i _
    rw [hrep]
    exact (mem_boundarySubmodule hp id (rotatingLine (k i))).1 (u i).2 z
  refine ⟨⟨w, hb⟩, funext fun i ↦ Subtype.ext (representativeL_injective hp (ContinuousMap.ext ?_))⟩
  intro z
  change representativeL hp (postcomposeW1pL ((coord i).restrictScalars ℝ) w) z =
    representativeL hp (u i).1 z
  rw [representative_postcomposeW1pL]
  exact hrep z i

private def domainCoordinatesEquiv (hp : 2 < p) (k : ι → ℤ) :
    boundarySubmodule hp id (splitRotatingPlanes k) ≃L[ℝ] (∀ i, RotatingW1p hp (k i)) :=
  ContinuousLinearEquiv.ofBijective (domainCoordinatesL hp k)
    (LinearMap.ker_eq_bot.2 (domainCoordinatesL_injective hp k))
    (LinearMap.range_eq_top.2 (domainCoordinatesL_surjective hp k))

private theorem splitCoordinates_commute (hp : 2 < p) (k : ι → ℤ) :
    (lpCoordinatesEquiv (p := p) (ι := ι)).toContinuousLinearMap.comp
        (splitBoundaryDbarL hp k) =
      (splitRotatingDbarL hp k).comp (domainCoordinatesEquiv hp k).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro u
  funext i
  change ((coord i).restrictScalars ℝ).compLpL p discMeasure (dbarL u.1) =
    dbarL (postcomposeW1pL ((coord i).restrictScalars ℝ) u.1)
  have h := (hasWeakConjWirtingerDerivOn u.1).clm_comp (coord i)
  have hV : valueL (postcomposeW1pL ((coord i).restrictScalars ℝ) u.1) =ᵐ[discMeasure]
      fun z ↦ valueL u.1 z i := by
    rw [valueL_postcomposeW1pL]
    exact ((coord i).restrictScalars ℝ).coeFn_compLpL _
  exact Lp.ext <| (((coord i).restrictScalars ℝ).coeFn_compLpL _).trans <|
    (h.congr_ae hV.symm).ae_eq (hasWeakConjWirtingerDerivOn _)

/-- Surjectivity in the vector-valued Sobolev graph when all partial indices are at least `-1`. -/
theorem splitBoundaryDbarL_surjective (hp : 2 < p) (k : ι → ℤ) (hk : ∀ i, -1 ≤ k i) :
    Function.Surjective (splitBoundaryDbarL hp k) := by
  intro f
  obtain ⟨v, hv⟩ := splitRotatingDbarL_surjective hp k hk (lpCoordinatesEquiv f)
  refine ⟨(domainCoordinatesEquiv hp k).symm v, lpCoordinatesEquiv.injective ?_⟩
  have h := DFunLike.congr_fun (splitCoordinates_commute hp k)
    ((domainCoordinatesEquiv hp k).symm v)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hv] using h

private theorem fredholm_index_of_equiv {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedAddCommGroup F']
    [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F] [NormedSpace ℝ F']
    {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} (e : E ≃L[ℝ] E') (e' : F ≃L[ℝ] F')
    (hc : e'.toContinuousLinearMap.comp T = S.comp e.toContinuousLinearMap) (hS : S.IsFredholm) :
    T.IsFredholm ∧ T.index = S.index := by
  have hT := (ContinuousLinearMap.isFredholm_iff_of_comp_eq e e' hc).2 hS
  have he₀ : e.toContinuousLinearMap.index = 0 := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] using e.toLinearEquiv.index_eq_zero
  have he'₀ : e'.toContinuousLinearMap.index = 0 := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] using e'.toLinearEquiv.index_eq_zero
  have hL : (e'.toContinuousLinearMap.comp T).index = e'.toContinuousLinearMap.index + T.index := by
    simpa only [ContinuousLinearMap.index_def] using e'.isFredholm.index_comp hT
  have hR : (S.comp e.toContinuousLinearMap).index = S.index + e.toContinuousLinearMap.index := by
    simpa only [ContinuousLinearMap.index_def] using hS.index_comp e.isFredholm
  have he := congrArg ContinuousLinearMap.index hc
  rw [hL, hR, he₀, he'₀, zero_add, add_zero] at he
  exact ⟨hT, he⟩

set_option maxHeartbeats 450000 in
/-- The vector-valued disc operator with split boundary condition has index `n + ∑ i, k i`. -/
theorem splitBoundaryDbarL_isFredholm_index (hp : 2 < p) (k : ι → ℤ) :
    (splitBoundaryDbarL hp k).IsFredholm ∧
      (splitBoundaryDbarL hp k).index = Fintype.card ι + ∑ i, k i := by
  have hS := splitRotatingDbarL_isFredholm_index hp k
  have hT := fredholm_index_of_equiv (T := splitBoundaryDbarL hp k) (S := splitRotatingDbarL hp k)
    (domainCoordinatesEquiv hp k) (lpCoordinatesEquiv (p := p) (ι := ι))
    (splitCoordinates_commute hp k) hS.1
  exact ⟨hT.1, hT.2.trans hS.2⟩

/-- The split boundary index persists under bounded real-linear zeroth-order perturbations. -/
theorem splitBoundaryDbarAddL_isFredholm_index (hp : 2 < p) (k : ι → ℤ)
    (A : DiscLp ((ι → ℂ) →L[ℝ] (ι → ℂ)) ∞) :
    (boundaryDbarAddL hp id (splitRotatingPlanes k) A).IsFredholm ∧
      (boundaryDbarAddL hp id (splitRotatingPlanes k) A).index = Fintype.card ι + ∑ i, k i := by
  obtain ⟨h, hi⟩ := splitBoundaryDbarL_isFredholm_index hp k
  obtain ⟨hA, hiA⟩ := isFredholm_index_boundaryDbarAddL hp id (splitRotatingPlanes k) A h
  exact ⟨hA, hiA.trans hi⟩

end JainFirst.DiscSobolev
