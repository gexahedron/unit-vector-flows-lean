module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourCollisionInterpolation

/-! A holomorphic comparison for an actual triple with a single collision pair. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem exists_holomorphic_comparison_of_parameter
    (q : ℂ → Fin 3 → OnePoint ℂ)
    (hc : ∀ i, ContinuousOn (fun w ↦ q w i) (closedBall (0 : ℂ) 1))
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w ↦ q w i) (ball 0 1))
    (φ : ℂ → ℂ) (hφ : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) 1)) (s : ℂ) (hs : s ≠ 0)
    (C : Set ℂ) (hC : C.Finite)
    (hφzero : ∀ z ∈ closedBall (0 : ℂ) 1, φ z = 0 ↔ z ∈ C)
    (hreg : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → Injective (q z))
    (hcol : ∀ z ∈ C, z ∈ ball (0 : ℂ) 1 ∧ q z 1 = q z 2 ∧ q z 0 ≠ q z 1 ∧
      ∃ m : ℕ, analyticOrderAt φ z = m ∧
        analyticOrderAt (fun w ↦ chartAt ℂ (q z 1) (q w 2) - chartAt ℂ (q z 1) (q w 1)) z = m) :
    ∃ g : ℂ → PGL(2, ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → ∀ i,
        g z • ![(OnePoint.infty : OnePoint ℂ), ↑(s * φ z), ↑(-(s * φ z))] i = q z i) ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
        (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  apply exists_projective_comparison_of_finite_collisions _ q C hC
  · intro z hz hzc
    refine ⟨?_, hreg z hz hzc⟩
    have hNz : φ z ≠ 0 := fun he ↦ hzc ((hφzero z hz).1 he)
    have hn : s * φ z ≠ -(s * φ z) := by
      intro he
      have hzero : (2 : ℂ) * (s * φ z) = 0 := by linear_combination he
      exact (mul_ne_zero (by norm_num) (mul_ne_zero hs hNz)) hzero
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  · intro z hz
    have hdata : ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
        (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
        (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
        ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, φ w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ i,
          GeneralLinearGroup.mkOfDetNeZero (A w) hd •
            ![(OnePoint.infty : OnePoint ℂ), ↑(s * φ w), ↑(-(s * φ w))] i = q w i := by
      by_cases hzc : z ∈ C
      · obtain ⟨ho, he, hthird, m, hm, hm'⟩ := hcol z hzc
        exact exists_local_interpolation_parameter_at_collision q hc hh φ hφ s hs ho he hthird hm' hm
      · exact exists_local_interpolation_parameter_away_zero q hc hh φ hφ s hs hz
          (fun he ↦ hzc ((hφzero z hz).1 he)) (hreg z hz hzc)
    obtain ⟨A, hd, hco, ha, hm⟩ := hdata
    refine ⟨A, hd, hco, ha, ?_⟩
    filter_upwards [hm, self_mem_nhdsWithin] with w hw hm
    exact fun hzc ↦ hw (fun he ↦ hzc ((hφzero w hm).1 he))

end JainFirst
