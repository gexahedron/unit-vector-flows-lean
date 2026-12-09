module

public import JainFirst.CompactnessG3bElliptic
public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Adjoint
public import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
public import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
public import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation.VariableStructure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

/-!
# Continuous interior representatives of Cauchy–Riemann annihilators

The formal-adjoint reflection is taken from the pinned Tau Ceti library. Interior
regularity is reused from `CompactnessG3bElliptic`, including exponents below two.
Two weak derivatives and the planar Sobolev embedding give continuity. No boundary
regularity or Fredholm assertion is used. The covector transport follows the newer
Tau Ceti `RoughCoefficients/Annihilator/Basic` proof, with the existing local
regularity theorem in place of the newer higher-order API.
-/

public noncomputable section

open Filter Complex MeasureTheory Module Set TopologicalSpace TauCeti
open scoped Topology NNReal ENNReal InnerProductSpace Distributions ComplexConjugate

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

private theorem sobolevCoefficients_of_smooth {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V}
    (hJ : ContDiffOn ℝ 1 J Ω) (hS : ContinuousOn S Ω) (r : ℝ≥0∞) :
    IsSobolevCRCoefficients r Ω J (fderiv ℝ J) S := by
  have hd : ContinuousOn (fderiv ℝ J) Ω :=
    hJ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl
  exact ⟨hasWeakFDerivOn_of_differentiableOn
    (hd.locallyIntegrableOn Ω.isOpen.measurableSet)
    (fun z hz ↦ (hJ.differentiableOn one_ne_zero z hz).differentiableAt
      (Ω.isOpen.mem_nhds hz)), hJ.continuousOn.memLpLoc, hd.memLpLoc, hS.memLpLoc⟩

private theorem exists_continuousOn_inner_annihilator {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {q r : ℝ≥0}
    (hJ : ContDiffOn ℝ 2 J Ω) (hS : ContDiffOn ℝ 1 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hq : 1 < q) (hr : 2 < r)
    (hqr : q ≤ r) (hrq : (r : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1)
    {v : ℂ → V} (hv : MemLpLoc q Ω v)
    (hann : ∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z), v z⟫_ℝ = 0) :
    ∃ g : ℂ → V, ContinuousOn g Ω ∧ v =ᵐ[volume.restrict Ω] g := by
  let ρ : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)
  have hρ (z : ℂ) : ρ z = -conj z := rfl
  let Ω' : Opens ℂ := ⟨ρ ⁻¹' Ω, Ω.isOpen.preimage ρ.continuous⟩
  have hmaps : MapsTo (fun z : ℂ ↦ -conj z) Ω' Ω := fun _ hz ↦ hz
  have hc := sobolevCoefficients_of_smooth (hJ.of_le (by norm_num)) hS.continuousOn
    (r : ℝ≥0∞)
  have hw := (hc.forall_integral_inner_eq_zero_iff hrq.le (Ω' := Ω')
    (fun _ ↦ Iff.rfl) hv).1 hann
  have hJJ : ∀ᵐ z ∂volume.restrict Ω',
      crReflectedAdjointCoeff J z * crReflectedAdjointCoeff J z = -1 := by
    filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with z hz
    exact (crReflectedAdjointCoeff_mul_self_eq_neg_one_iff z).2 (hJ2 _ (hmaps hz))
  have hJ' : ContDiffOn ℝ 1 (crReflectedAdjointCoeff J) Ω' :=
    (hJ.crReflectedAdjointCoeff hmaps).of_le (by norm_num)
  have hS' : ContDiffOn ℝ 1 (crReflectedAdjointZeroth (fderiv ℝ J) S) Ω' :=
    (hJ.fderiv_of_isOpen Ω.isOpen (by norm_num)).crReflectedAdjointZeroth hS hmaps
  have hreg : MemWkpLoc q Ω' 2 (fun z ↦ v (-conj z)) :=
    hw.memWkpLoc_succ (hc.crReflectedAdjoint hmaps) hr hJJ hrq hqr
      (hJ'.memWkpLoc Subset.rfl) (hS'.memWkpLoc Subset.rfl) memWkpLoc_zero_fun
  have hback : MemWkpLoc q Ω 2 v := by
    have hmapback : MapsTo (fun z ↦ ρ z + 0) Ω Ω' := by
      intro z hz
      change ρ (ρ z + 0) ∈ Ω
      simpa [hρ] using hz
    simpa [hρ] using hreg.comp_continuousLinearEquiv_add ρ 0 hmapback
  apply hback.exists_continuousOn_ae_eq_of_two_lt_mul
    (by exact_mod_cast hq.le)
  have hq' : (1 : ℝ≥0∞) < q := by exact_mod_cast hq
  simpa [mul_comm] using ENNReal.mul_lt_mul_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hq'

private theorem exists_contDiffOn_one_inner_annihilator {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {q r : ℝ≥0}
    (hJ : ContDiffOn ℝ 3 J Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hq : 1 < q) (hr : 2 < r)
    (hqr : q ≤ r) (hrq : (r : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1)
    {v : ℂ → V} (hv : MemLpLoc q Ω v)
    (hann : ∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z), v z⟫_ℝ = 0) :
    ∃ g : ℂ → V, ContDiffOn ℝ 1 g Ω ∧ v =ᵐ[volume.restrict Ω] g := by
  let ρ : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)
  have hρ (z : ℂ) : ρ z = -conj z := rfl
  let Ω' : Opens ℂ := ⟨ρ ⁻¹' Ω, Ω.isOpen.preimage ρ.continuous⟩
  have hmaps : MapsTo (fun z : ℂ ↦ -conj z) Ω' Ω := fun _ hz ↦ hz
  have hc := sobolevCoefficients_of_smooth (hJ.of_le (by norm_num)) hS.continuousOn
    (r : ℝ≥0∞)
  have hw := (hc.forall_integral_inner_eq_zero_iff hrq.le (Ω' := Ω')
    (fun _ ↦ Iff.rfl) hv).1 hann
  have hJJ : ∀ᵐ z ∂volume.restrict Ω',
      crReflectedAdjointCoeff J z * crReflectedAdjointCoeff J z = -1 := by
    filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with z hz
    exact (crReflectedAdjointCoeff_mul_self_eq_neg_one_iff z).2 (hJ2 _ (hmaps hz))
  have hJ' : ContDiffOn ℝ 2 (crReflectedAdjointCoeff J) Ω' :=
    (hJ.crReflectedAdjointCoeff hmaps).of_le (by norm_num)
  have hS' : ContDiffOn ℝ 2 (crReflectedAdjointZeroth (fderiv ℝ J) S) Ω' :=
    (hJ.fderiv_of_isOpen Ω.isOpen (by norm_num)).crReflectedAdjointZeroth hS hmaps
  have hreg : MemWkpLoc q Ω' 3 (fun z ↦ v (-conj z)) :=
    hw.memWkpLoc_succ (hc.crReflectedAdjoint hmaps) hr hJJ hrq hqr
      (hJ'.memWkpLoc Subset.rfl) (hS'.memWkpLoc Subset.rfl) memWkpLoc_zero_fun
  have hback : MemWkpLoc q Ω 3 v := by
    have hmapback : MapsTo (fun z ↦ ρ z + 0) Ω Ω' := by
      intro z hz
      change ρ (ρ z + 0) ∈ Ω
      simpa [hρ] using hz
    simpa [hρ] using hreg.comp_continuousLinearEquiv_add ρ 0 hmapback
  obtain ⟨Dv, hDv, hDv2⟩ := hback.exists_weakFDeriv_of_isOpen
  have hq' : (1 : ℝ≥0∞) < q := by exact_mod_cast hq
  have h2q : (2 : ℝ≥0∞) < 2 * q := by
    simpa [mul_comm] using ENNReal.mul_lt_mul_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hq'
  obtain ⟨Dg, hDg, hDae⟩ := hDv2.exists_continuousOn_ae_eq_of_two_lt_mul
    (by exact_mod_cast hq.le) h2q
  obtain ⟨g, hg, hag, -⟩ := (hDv.congr_ae_deriv hDae).exists_contDiffOn_succ_ae_eq
    (n := 0) (contDiffOn_zero.2 hDg)
  exact ⟨g, by simpa using hg, hag⟩

/-- A locally `Lᑫ` covector field annihilating a `C²` real Cauchy–Riemann operator
with `C¹` zeroth-order term has a continuous representative on its open domain.
The auxiliary finite exponent `r` only needs `r > 2`, `q ≤ r`, and `1/r + 1/q < 1`. -/
theorem exists_continuousOn_covector_annihilator {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {q r : ℝ≥0}
    (hJ : ContDiffOn ℝ 2 J Ω) (hS : ContDiffOn ℝ 1 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hq : 1 < q) (hr : 2 < r)
    (hqr : q ≤ r) (hrq : (r : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1)
    {η : ℂ → V →L[ℝ] ℝ} (hη : MemLpLoc q Ω η)
    (hann : ∀ φ : 𝓓(Ω, V), ∫ z, η z (fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z)) = 0) :
    ∃ g : ℂ → V →L[ℝ] ℝ, ContinuousOn g Ω ∧ η =ᵐ[volume.restrict Ω] g := by
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := toEuclidean
  let P := L.arrowCongr L
  let Q := L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let R := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V)))).symm
  let T := R.toContinuousLinearEquiv
  have hT (f : StrongDual ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V))))
      (x : EuclideanSpace ℝ (Fin (finrank ℝ V))) : ⟪x, T f⟫_ℝ = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hP2 (z : ℂ) (hz : z ∈ Ω) : P (J z) * P (J z) = -1 := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [P] using congrArg L (congrArg (fun A : V →L[ℝ] V ↦ A (L.symm x)) (hJ2 z hz))
  have hpair : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin (finrank ℝ V))),
      ∫ z, ⟪fderiv ℝ (φ : ℂ → _) z 1 + P (J z) (fderiv ℝ (φ : ℂ → _) z I) +
        P (S z) (φ z), T (Q (η z))⟫_ℝ = 0 := by
    intro φ
    rw [← hann (TestFunction.postcompCLM (L.symm : _ →L[ℝ] V) φ)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z ↦ by
      simp [hT, P, Q, L.symm.comp_fderiv]
  obtain ⟨g, hg, hag⟩ := exists_continuousOn_inner_annihilator
    (P.contDiff.comp_contDiffOn hJ) (P.contDiff.comp_contDiffOn hS) hP2 hq hr hqr hrq
    ((hη.clm_comp Q.toContinuousLinearMap).clm_comp T.toContinuousLinearMap) hpair
  refine ⟨fun z ↦ Q.symm (T.symm (g z)),
    Q.symm.continuous.comp_continuousOn (T.symm.continuous.comp_continuousOn hg), ?_⟩
  filter_upwards [hag] with z hz
  apply Q.injective
  rw [Q.apply_symm_apply]
  apply T.injective
  rw [T.apply_symm_apply]
  exact hz

private theorem exists_regularizingExponent {q : ℝ≥0} (hq : 1 < q) :
    ∃ r : ℝ≥0, 2 < r ∧ q ≤ r ∧ (r : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1 := by
  have hqinv : (q : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by exact_mod_cast hq)
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹) atTop
      (nhds ((q : ℝ≥0∞)⁻¹)) := by
    simpa using ENNReal.tendsto_inv_nat_nhds_zero.add_const ((q : ℝ≥0∞)⁻¹)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hqinv))
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 : ℝ) (q : ℝ))
  have hm2 : (2 : ℝ≥0) < m := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hm)
  have hmq : q < m := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hm)
  refine ⟨(max N m : ℕ), hm2.trans_le ?_, hmq.le.trans ?_, ?_⟩
  · exact_mod_cast le_max_right N m
  · exact_mod_cast le_max_right N m
  · exact_mod_cast hN (max N m) (le_max_left N m)

/-- Interior continuity holds for every finite exponent `q > 1`. The auxiliary
coefficient exponent in `exists_continuousOn_covector_annihilator` is chosen in the proof. -/
theorem exists_continuousOn_covector_annihilator_of_one_lt {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {q : ℝ≥0∞}
    (hJ : ContDiffOn ℝ 2 J Ω) (hS : ContDiffOn ℝ 1 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hq : 1 < q) (hqt : q ≠ ∞)
    {η : ℂ → V →L[ℝ] ℝ} (hη : MemLpLoc q Ω η)
    (hann : ∀ φ : 𝓓(Ω, V), ∫ z, η z (fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z)) = 0) :
    ∃ g : ℂ → V →L[ℝ] ℝ, ContinuousOn g Ω ∧ η =ᵐ[volume.restrict Ω] g := by
  lift q to ℝ≥0 using hqt
  have hq' : (1 : ℝ≥0) < q := by exact_mod_cast hq
  obtain ⟨r, hr, hqr, hrq⟩ := exists_regularizingExponent hq'
  exact exists_continuousOn_covector_annihilator hJ hS hJ2 hq' hr hqr hrq hη hann

private theorem ae_zero_of_inner_annihilator_on_open {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {q r : ℝ≥0}
    (hΩc : IsPreconnected (Ω : Set ℂ))
    (hJ : ContDiffOn ℝ 3 J Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hq : 1 < q) (hr : 2 < r)
    (hqr : q ≤ r) (hrq : (r : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ < 1)
    {v : ℂ → V} (hv : MemLpLoc q Ω v)
    (hann : ∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z), v z⟫_ℝ = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (hzero : v =ᵐ[volume.restrict U] 0) : v =ᵐ[volume.restrict Ω] 0 := by
  obtain ⟨g, hg, hvg⟩ := exists_contDiffOn_one_inner_annihilator
    hJ hS hJ2 hq hr hqr hrq hv hann
  have hgU : g =ᵐ[volume.restrict U] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUΩ hvg, hzero] with z hvz hz
    exact hvz.symm.trans hz
  have hgzero : EqOn g 0 U := MeasureTheory.Measure.eqOn_open_of_ae_eq hgU hU
    (hg.continuousOn.mono hUΩ) continuousOn_const
  have hannG : ∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z), g z⟫_ℝ = 0 := by
    intro φ
    rw [← hann φ]
    apply integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict hvg] with z hz
    by_cases hzΩ : z ∈ Ω
    · rw [hz hzΩ]
    · have hzs : z ∉ tsupport (φ : ℂ → V) := fun h ↦ hzΩ (φ.tsupport_subset h)
      simp [fderiv_of_notMem_tsupport ℝ hzs, image_eq_zero_of_notMem_tsupport hzs]
  let ρ : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)
  have hρ (z : ℂ) : ρ z = -conj z := rfl
  let Ω' : Opens ℂ := ⟨ρ ⁻¹' Ω, Ω.isOpen.preimage ρ.continuous⟩
  have hmaps : MapsTo (fun z : ℂ ↦ -conj z) Ω' Ω := fun _ hz ↦ hz
  have hc := sobolevCoefficients_of_smooth (hJ.of_le (by norm_num)) hS.continuousOn
    (r : ℝ≥0∞)
  have hw := (hc.forall_integral_inner_eq_zero_iff hrq.le (Ω' := Ω')
    (fun _ ↦ Iff.rfl) (hg.continuousOn.memLpLoc (p := (q : ℝ≥0∞)))).1 hannG
  rw [← fderiv_crReflectedAdjointCoeff] at hw
  have hJ' : ContDiffOn ℝ 1 (crReflectedAdjointCoeff J) Ω' :=
    (hJ.crReflectedAdjointCoeff hmaps).of_le (by norm_num)
  have hS' : ContDiffOn ℝ 1 (crReflectedAdjointZeroth (fderiv ℝ J) S) Ω' :=
    (hJ.fderiv_of_isOpen Ω.isOpen (by norm_num)).crReflectedAdjointZeroth
      (hS.of_le (by norm_num)) hmaps
  have hgρ : ContDiffOn ℝ 1 (fun z ↦ g (-conj z)) Ω' := by
    simpa only [Function.comp_def, hρ] using hg.comp ρ.contDiff.contDiffOn (fun _ hz ↦ hz)
  have heq := (isWeakCRSolution_iff_of_contDiffOn hJ' hS'.continuousOn hgρ
    continuousOn_const).1 hw
  have hJJ (z : ℂ) (hz : z ∈ Ω') :
      crReflectedAdjointCoeff J z ∘L crReflectedAdjointCoeff J z =
        -ContinuousLinearMap.id ℝ V := by
    exact (crReflectedAdjointCoeff_mul_self_eq_neg_one_iff z).2 (hJ2 _ (hmaps hz))
  have hbound : ∀ z ∈ Ω', ∃ B, ∀ᶠ w in 𝓝 z,
      ‖crReflectedAdjointZeroth (fderiv ℝ J) S w‖ ≤ B := by
    intro z hz
    refine ⟨‖crReflectedAdjointZeroth (fderiv ℝ J) S z‖ + 1, ?_⟩
    exact ((hS'.continuousOn.continuousAt (Ω'.isOpen.mem_nhds hz)).norm.eventually
      (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hU'ne : (ρ ⁻¹' U).Nonempty := by
    obtain ⟨z, hz⟩ := hUne
    exact ⟨ρ.symm z, by simpa using hz⟩
  have hzref := eqOn_zero_of_contDiffOn_of_eqOn_zero_of_complexStructure Ω'.isOpen
    (ρ.toHomeomorph.isPreconnected_preimage.2 hΩc) hJ' hJJ hgρ
    (hS'.continuousOn.aestronglyMeasurable Ω'.isOpen.measurableSet) hbound heq
    (hU.preimage ρ.continuous) hU'ne (fun _ hz ↦ hUΩ hz)
    (fun z hz ↦ hgzero (by change ρ z ∈ U at hz; simpa only [hρ] using hz))
  have hgon : EqOn g 0 Ω := by
    intro z hz
    have hmem : ρ z ∈ Ω' := by change ρ (ρ z) ∈ Ω; simpa [hρ] using hz
    simpa [hρ] using hzref hmem
  exact hvg.trans (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hgon)

/-- A locally `Lᑫ` covector annihilator which vanishes on one nonempty open interior
region vanishes on the connected domain. This is the adjoint continuation step
needed when parameter variations are frozen on boundary collars. -/
theorem ae_zero_of_covector_annihilator_on_open {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {J S : ℂ → V →L[ℝ] V} {q : ℝ≥0∞}
    (hΩc : IsPreconnected (Ω : Set ℂ))
    (hJ : ContDiffOn ℝ 3 J Ω) (hS : ContDiffOn ℝ 2 S Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hq : 1 < q) (hqt : q ≠ ∞)
    {η : ℂ → V →L[ℝ] ℝ} (hη : MemLpLoc q Ω η)
    (hann : ∀ φ : 𝓓(Ω, V), ∫ z, η z (fderiv ℝ (φ : ℂ → V) z 1 +
      J z (fderiv ℝ (φ : ℂ → V) z I) + S z (φ z)) = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (hzero : η =ᵐ[volume.restrict U] 0) : η =ᵐ[volume.restrict Ω] 0 := by
  lift q to ℝ≥0 using hqt
  have hq' : (1 : ℝ≥0) < q := by exact_mod_cast hq
  obtain ⟨r, hr, hqr, hrq⟩ := exists_regularizingExponent hq'
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := toEuclidean
  let P := L.arrowCongr L
  let Q := L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V)))).symm
    |>.toContinuousLinearEquiv
  have hT (f : StrongDual ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V))))
      (x : EuclideanSpace ℝ (Fin (finrank ℝ V))) : ⟪x, T f⟫_ℝ = f x := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hP2 (z : ℂ) (hz : z ∈ Ω) : P (J z) * P (J z) = -1 := by
    apply ContinuousLinearMap.ext
    intro x
    simpa [P] using congrArg L (congrArg (fun A : V →L[ℝ] V ↦ A (L.symm x)) (hJ2 z hz))
  have hpair : ∀ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin (finrank ℝ V))),
      ∫ z, ⟪fderiv ℝ (φ : ℂ → _) z 1 + P (J z) (fderiv ℝ (φ : ℂ → _) z I) +
        P (S z) (φ z), T (Q (η z))⟫_ℝ = 0 := by
    intro φ
    rw [← hann (TestFunction.postcompCLM (L.symm : _ →L[ℝ] V) φ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp [hT, P, Q, L.symm.comp_fderiv])
  have hz := ae_zero_of_inner_annihilator_on_open hΩc
    (P.contDiff.comp_contDiffOn hJ) (P.contDiff.comp_contDiffOn hS) hP2 hq' hr hqr hrq
    ((hη.clm_comp Q.toContinuousLinearMap).clm_comp T.toContinuousLinearMap) hpair
    hU hUne hUΩ (hzero.mono fun z hz ↦ by simp [hz])
  filter_upwards [hz] with z hz
  apply Q.injective
  apply T.injective
  change T (Q (η z)) = T (Q 0)
  have hz' : T (Q (η z)) = 0 := hz
  simpa only [map_zero] using hz'

end JainFirst.UREG
