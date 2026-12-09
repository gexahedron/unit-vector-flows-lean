module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourParametricInterpolation
import all JainFirst.PaperFaithful.Pearl2.MaslovFourParametricInterpolation
import all JainFirst.J0TriangleComparisonConstruction
import all JainFirst.J0ProjectiveInterpolation

/-! Literal local projective comparisons at a collision of finite order. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

theorem exists_local_interpolation_parameter_at_collision
    (q : ℂ → Fin 3 → OnePoint ℂ)
    (hc : ∀ i, ContinuousOn (fun w ↦ q w i) (closedBall (0 : ℂ) 1))
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w ↦ q w i) (ball 0 1))
    (φ : ℂ → ℂ) (hφ : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) 1))
    (s : ℂ) (hs : s ≠ 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hcollision : q z 1 = q z 2) (hthird : q z 0 ≠ q z 1) {m : ℕ}
    (hQord : analyticOrderAt (fun w ↦ chartAt ℂ (q z 1) (q w 2) - chartAt ℂ (q z 1) (q w 1)) z = m)
    (hφord : analyticOrderAt φ z = m) :
    ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, φ w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ i,
        GeneralLinearGroup.mkOfDetNeZero (A w) hd •
          ![(OnePoint.infty : OnePoint ℂ), ↑(s * φ w), ↑(-(s * φ w))] i = q w i := by
  let p := q z 1
  obtain ⟨G, hG⟩ := chart_as_mobius p
  let b (w : ℂ) := chartAt ℂ p (q w 1)
  let c (w : ℂ) := chartAt ℂ p (q w 2)
  have hzC := ball_subset_closedBall hz
  have hb : AnalyticAt ℂ b z :=
    (chart_coordinate_regular (hc 1) (hh 1) hzC p (mem_chart_source ℂ _)).2 hz
  have hc' : AnalyticAt ℂ c z :=
    (chart_coordinate_regular (hc 2) (hh 2) hzC p (by rw [← hcollision]; exact mem_chart_source ℂ _)).2 hz
  have hbc : b z = c z := congrArg (chartAt ℂ p) hcollision
  have hord : analyticOrderAt (fun w ↦ b w - c w) z = m := by
    have he : (fun w ↦ b w - c w) = -(fun w ↦ c w - b w) := by
      funext w
      simp only [Pi.neg_apply]
      ring
    rw [he, analyticOrderAt_neg]
    exact hQord
  obtain ⟨d, hd, hdn, hdiff⟩ := exists_analytic_quotient_of_equal_order (hb.sub hc') (hφ z hzC) hord hφord
  have hpc : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z,
      (b w : OnePoint ℂ) = G • q w 1 ∧ (c w : OnePoint ℂ) = G • q w 2 := by
    have hsrc₁ := (hc 1 z hzC).eventually ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ _))
    have hsrc₂ := (hc 2 z hzC).eventually ((chartAt ℂ p).open_source.mem_nhds
      (show q z 2 ∈ (chartAt ℂ p).source by rw [← hcollision]; exact mem_chart_source ℂ _))
    filter_upwards [hsrc₁, hsrc₂] with w hw1 hw2
    exact ⟨(hG _ hw1).symm, (hG _ hw2).symm⟩
  let f (w : ℂ) := G • q w 0
  have hfc : ContinuousOn f (closedBall (0 : ℂ) 1) := (continuous_const_smul G).comp_continuousOn (hc 0)
  have hfh : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (ball 0 1) := by
    have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun a : OnePoint ℂ ↦ G • a) :=
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := 1) G).mdifferentiable one_ne_zero
    exact h.comp_mdifferentiableOn (hh 0)
  obtain ⟨x, y, hxy, -, -, haxy, hxyrep⟩ := exists_local_homogeneous_lift hfc hfh hzC
  obtain ⟨hx, hy⟩ := haxy hz
  have hxy0 := mem_of_mem_nhdsWithin hzC hxyrep
  have hpc0 := mem_of_mem_nhdsWithin hzC hpc
  have hxb : x z - y z * b z ≠ 0 := by
    apply (homogeneous_point_ne_coe_iff _ _ _ (hxy z)).1
    rw [hxy0 (hxy z), hpc0.1]
    exact (MulAction.injective G).ne hthird
  apply local_interpolation_with_parameter q φ s hs G x y b c d hxy
  · intro g hg
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hx.continuousAt.continuousWithinAt
    · exact hy.continuousAt.continuousWithinAt
    · exact hb.continuousAt.continuousWithinAt
    · exact hc'.continuousAt.continuousWithinAt
    · exact hd.continuousAt.continuousWithinAt
  · intro _ g hg
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hb
    · exact hc'
    · exact hd
  · rw [det_collisionInterpolationMatrix, ← hbc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) hdn) hxb) hxb
  · filter_upwards [hxyrep, hpc] with w hw1 hw2
    exact ⟨hw1 (hxy w), hw2⟩
  · exact (hdiff.filter_mono nhdsWithin_le_nhds).mono fun _ hw _ ↦ hw

end JainFirst
