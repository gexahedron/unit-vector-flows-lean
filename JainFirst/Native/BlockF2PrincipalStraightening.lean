module

public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Local exact straightening of the principal strip coefficient

Near a given complex structure the elementary operator
`(1 - J₀ J)/2` is invertible, intertwines the structures, and has a smooth
inverse. This removes the principal error before compact-core localization.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The exact algebraic intertwiner for two nearby principal structures. -/
@[expose] def stripPrincipalStraightener (J₀ J : V →L[ℝ] V) : V →L[ℝ] V :=
  ((2 : ℝ)⁻¹) • (1 - J₀ * J)

theorem stripPrincipalStraightener_intertwines {J₀ J : V →L[ℝ] V}
    (h₀ : J₀ * J₀ = -1) (hJ : J * J = -1) :
    J₀ * stripPrincipalStraightener J₀ J = stripPrincipalStraightener J₀ J * J := by
  rw [stripPrincipalStraightener, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc J₀ J₀ J,
    mul_assoc J₀ J J, h₀, hJ, neg_mul, mul_neg, one_mul, mul_one,
    sub_neg_eq_add, sub_neg_eq_add, add_comm]

theorem stripPrincipalStraightener_self {J : V →L[ℝ] V} (hJ : J * J = -1) :
    stripPrincipalStraightener J J = ContinuousLinearMap.id ℝ V := by
  rw [stripPrincipalStraightener, hJ, sub_neg_eq_add]
  ext v
  simp only [smul_apply, add_apply, one_apply_eq_self,
    ContinuousLinearMap.id_apply, ← two_smul ℝ v, smul_smul]
  norm_num

variable [CompleteSpace V] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A smooth principal coefficient squaring to minus the identity has a smooth exact
intertwiner and smooth inverse on an open neighbourhood of each point. -/
theorem exists_local_stripPrincipalStraightener
    {U : Set X} (hU : IsOpen U) (J : X → V →L[ℝ] V)
    (hJ : ContDiffOn ℝ ∞ J U) (hSq : ∀ z ∈ U, J z * J z = -1) {z₀ : X} (hz₀ : z₀ ∈ U) :
    ∃ O ⊆ U, IsOpen O ∧ z₀ ∈ O ∧
      let A := fun z ↦ stripPrincipalStraightener (J z₀) (J z)
      let B := fun z ↦ (A z).inverse
      ContDiffOn ℝ ∞ A O ∧ ContDiffOn ℝ ∞ B O ∧
        ∀ z ∈ O, LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) ∧
          (J z₀) * A z = A z * J z := by
  let A := fun z ↦ stripPrincipalStraightener (J z₀) (J z)
  have hA : ContDiffOn ℝ ∞ A U := by
    unfold A stripPrincipalStraightener
    exact (contDiffOn_const (c := (2 : ℝ)⁻¹)).smul
      (contDiffOn_const.sub (contDiffOn_const.mul hJ))
  have hAd := hA.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hA0 : A z₀ = ContinuousLinearMap.id ℝ V :=
    stripPrincipalStraightener_self (hSq z₀ hz₀)
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖A z - ContinuousLinearMap.id ℝ V‖ < 1 := by
    have hId : ContinuousAt (fun _ : X ↦ ContinuousLinearMap.id ℝ V) z₀ := continuousAt_const
    have hc : ContinuousAt (fun z ↦ ‖A z - ContinuousLinearMap.id ℝ V‖) z₀ :=
      (hAd.sub hId).norm
    have ht : Tendsto (fun z ↦ ‖A z - ContinuousLinearMap.id ℝ V‖) (𝓝 z₀) (𝓝 0) := by
      simpa only [hA0, sub_self, norm_zero] using hc.tendsto
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  have hI : ∀ᶠ z in 𝓝 z₀, (A z).IsInvertible := by
    filter_upwards [hsmall] with z hz
    apply ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt
      (L := ContinuousLinearMap.id ℝ V) (C := 1) Function.surjective_id (fun v ↦ by simp)
    simpa only [one_mul] using hz
  obtain ⟨T, hT, hTo, hzT⟩ := mem_nhds_iff.mp hI
  let O := U ∩ T
  have hI' (z : X) (hz : z ∈ O) : (A z).IsInvertible := hT hz.2
  have hAO := hA.mono (show O ⊆ U from inter_subset_left)
  refine ⟨O, inter_subset_left, hU.inter hTo, ⟨hz₀, hzT⟩, hAO, hAO.clm_inverse hI', ?_⟩
  intro z hz
  change LeftInverse ((A z).inverse) (A z) ∧ RightInverse ((A z).inverse) (A z) ∧
    J z₀ * A z = A z * J z
  obtain ⟨e, he⟩ := hI' z hz
  rw [← he, ContinuousLinearMap.inverse_equiv]
  refine ⟨e.symm_apply_apply, e.apply_symm_apply, ?_⟩
  rw [he]
  exact stripPrincipalStraightener_intertwines (hSq z₀ hz₀) (hSq z hz.1)

end JainFirst.Native.Slice.Block
