module

public import JainFirst.PaperFaithful.Pearl2.DiagonalFieldChain
public import JainFirst.PaperFaithful.Pearl2.DiagonalRateDescent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveField
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates
import all JainFirst.PaperFaithful.Pearl2.DiagonalRateDescent
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-! Exact homogeneous mass derivatives and the actual projective descent equation. -/

public noncomputable section

open Function Filter Matrix Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

def averageRate (q : ProjectiveTrine) : ℝ :=
  ∑ k, projectiveMass q k * projectiveRate q k

private def homogeneousMass (g v : Fin 4 → ℝ) (t : ℝ) (k : Fin 4) : ℝ :=
  (Real.exp (-g k * t) * v k) ^ 2

private def totalMass (g v : Fin 4 → ℝ) (t : ℝ) : ℝ :=
  ∑ k, homogeneousMass g v t k

private theorem totalMass_zero (g v : Fin 4 → ℝ) : totalMass g v 0 = v ⬝ᵥ v := by
  simp [totalMass, homogeneousMass, dotProduct, pow_two]

private theorem homogeneousMass_derivative (g v : Fin 4 → ℝ) (k : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ homogeneousMass g v t k) (-2 * g k * (v k) ^ 2) 0 := by
  have he := ((hasDerivAt_id (0 : ℝ)).const_mul (-g k)).exp
  have hm := (he.mul_const (v k)).pow 2
  convert hm using 1
  · funext t
    simp [homogeneousMass]
  · simp
    ring

private theorem totalMass_derivative (g v : Fin 4 → ℝ) :
    HasDerivAt (totalMass g v) (∑ k, -2 * g k * (v k) ^ 2) 0 :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ ↦ homogeneousMass_derivative g v k)

private theorem projectiveMass_mk_square (v : Fin 4 → ℝ) (hv : v ≠ 0) (k : Fin 4) :
    projectiveMass (Projectivization.mk ℝ v hv) k = (v k) ^ 2 / (v ⬝ᵥ v) := by
  rw [projectiveMass, projector_mk, rankOneProjector_apply, pow_two]

/-- The actual projective coordinate masses differentiate by the
specified homogeneous rates and their mass-weighted average. -/
theorem frozen_mass_hasDerivAt (q : ProjectiveTrine) (i : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ projectiveMass (frozenRateAction t q) i)
      (2 * (averageRate q - projectiveRate q i) * projectiveMass q i) 0 := by
  induction q using Projectivization.ind with
  | h v hv =>
    let q := Projectivization.mk ℝ v hv
    let g := projectiveRate q
    have hD : v ⬝ᵥ v ≠ 0 := dotProduct_self_eq_zero.not.mpr hv
    have hF : (fun t : ℝ ↦ projectiveMass (frozenRateAction t q) i) =
        fun t ↦ homogeneousMass g v t i / totalMass g v t := by
      funext t
      rw [frozenRateAction_mk, projectiveMass_mk_square]
      simp [homogeneousMass, totalMass, rateLinearMap, dotProduct, pow_two, g, q]
    have hAvg : (∑ j, -2 * g j * (v j) ^ 2) = -2 * (v ⬝ᵥ v) * averageRate q := by
      rw [averageRate, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [projectiveMass_mk_square]
      change -2 * g j * (v j) ^ 2 =
        -2 * (v ⬝ᵥ v) * (((v j) ^ 2 / (v ⬝ᵥ v)) * g j)
      field_simp [hD]
    have hDen : totalMass g v 0 ≠ 0 := by rwa [totalMass_zero]
    have h := (homogeneousMass_derivative g v i).div (totalMass_derivative g v) hDen
    change HasDerivAt (fun t : ℝ ↦ projectiveMass (frozenRateAction t q) i) _ 0
    rw [hF]
    convert h using 1
    rw [hAvg, totalMass_zero, projectiveMass_mk_square]
    simp only [homogeneousMass, mul_zero, Real.exp_zero, one_mul]
    field_simp [hD]
    ring

private theorem moment_eq_mass_sum (q : ProjectiveTrine) :
    rp3Function q = ∑ i, projectiveMass q i * i.val := by
  induction q using Projectivization.ind with
  | h v hv =>
    simp only [rp3Function, projectiveMomentFunction_mk, projectiveMass_mk_square,
      Real.norm_eq_abs, sq_abs, dotProduct, ← pow_two, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring

/-- Along the actual infinitesimal projective action, the actual RP3
Morse function differentiates to minus twice the rate covariance. -/
theorem frozen_morse_hasDerivAt (q : ProjectiveTrine) :
    HasDerivAt (fun t : ℝ ↦ rp3Function (frozenRateAction t q))
      (-2 * rateCovariance (projectiveMass q)) 0 := by
  have he : (fun t : ℝ ↦ rp3Function (frozenRateAction t q)) =
      fun t ↦ ∑ i : Fin 4, projectiveMass (frozenRateAction t q) i * (i.val : ℝ) :=
    funext fun t ↦ moment_eq_mass_sum _
  rw [he]
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ ↦ (frozen_mass_hasDerivAt q i).mul_const (i.val : ℝ))
  convert hd using 1
  simp only [rateCovariance, projectiveRate, averageRate, Fin.sum_univ_four]
  ring

private theorem two_positive_masses_of_regular (q : ProjectiveTrine)
    (hq : mfderiv 𝕀 𝓘(ℝ) rp3Function q ≠ 0) :
    ∃ i j : Fin 4, i ≠ j ∧ 0 < projectiveMass q i ∧ 0 < projectiveMass q j := by
  induction q using Projectivization.ind with
  | h v hv =>
    have hD : v ⬝ᵥ v ≠ 0 := dotProduct_self_eq_zero.not.mpr hv
    have hpos : 0 < v ⬝ᵥ v := by
      apply lt_of_le_of_ne _ (fun h ↦ hD h.symm)
      exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (v i))
    have hvOne : ∃ k : Fin 4, v k ≠ 0 := by
      by_contra h
      exact hv (funext fun k ↦ not_not.mp (fun hk ↦ h ⟨k, hk⟩))
    obtain ⟨k, hk⟩ := hvOne
    by_cases he : ∃ j : Fin 4, j ≠ k ∧ v j ≠ 0
    · obtain ⟨j, hj, hjv⟩ := he
      refine ⟨j, k, hj, ?_, ?_⟩ <;> rw [projectiveMass_mk_square]
      · exact div_pos (sq_pos_of_ne_zero hjv) hpos
      · exact div_pos (sq_pos_of_ne_zero hk) hpos
    · have hz (j : Fin 4) (hj : j ≠ k) : v j = 0 :=
        not_not.mp (fun h ↦ he ⟨j, hj, h⟩)
      have hline : Projectivization.mk ℝ v hv = coordinateLine k := by
        rw [coordinateLine, mk_eq_mk_iff']
        refine ⟨v k, ?_⟩
        change v k • Pi.single k (1 : ℝ) = v
        ext j
        by_cases hj : j = k
        · subst j
          simp
        · simp [hj, hz j hj]
      exact (hq (hline.symm ▸ rp3_coordinateLine_critical k)).elim

theorem adaptiveField_mvfderiv_lt_zero (q : ProjectiveTrine)
    (hq : mfderiv 𝕀 𝓘(ℝ) rp3Function q ≠ 0) :
    mvfderiv 𝕀 rp3Function q (adaptiveField q) < 0 := by
  have hF : MDifferentiableAt 𝕀 𝓘(ℝ) rp3Function q :=
    rp3_isMorse.contMDiff.mdifferentiableAt (by simp)
  have hLeft : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ rp3Function (frozenRateAction t q)) 0 1 =
      -2 * rateCovariance (projectiveMass q) := by
    rw [mfderiv_eq_fderiv, (frozen_morse_hasDerivAt q).hasFDerivAt.fderiv]
    simp [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]
  have hSlope : mvfderiv 𝕀 rp3Function q (adaptiveField q) =
      -2 * rateCovariance (projectiveMass q) :=
    (adaptiveField_chain_at_zero hF).symm.trans hLeft
  have hpos := rateCovariance_pos (projectiveMass q) (projectiveMass_nonneg q)
    (projectiveMass_sum q) (two_positive_masses_of_regular q hq)
  rw [hSlope]
  exact mul_neg_of_neg_of_pos (by norm_num) hpos

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
