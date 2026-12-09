module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourProjectiveComparison
public import JainFirst.J0TriangleComparisonConstruction
import all JainFirst.J0TriangleComparisonConstruction
import all JainFirst.J0ProjectiveInterpolation
import all JainFirst.J0ActionFields
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! The interpolation matrix for a literal holomorphic source parameter. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem local_interpolation_with_parameter
    (q : ℂ → Fin 3 → OnePoint ℂ) (φ : ℂ → ℂ) (s : ℂ) (hs : s ≠ 0)
    (G : GL (Fin 2) ℂ) {z : ℂ} (x y b c d : ℂ → ℂ)
    (hxy : ∀ w, ![x w, y w] ≠ (0 : Fin 2 → ℂ))
    (hcont : ∀ f ∈ ({x, y, b, c, d} : Set (ℂ → ℂ)),
      ContinuousWithinAt f (closedBall (0 : ℂ) 1) z)
    (han : z ∈ ball (0 : ℂ) 1 → ∀ f ∈ ({x, y, b, c, d} : Set (ℂ → ℂ)),
      AnalyticAt ℂ f z)
    (hdet : (collisionInterpolationMatrix s (x z) (y z) (b z) (c z) (d z)).det ≠ 0)
    (hcoords : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z,
      (OnePoint.equivProjectivization ℂ).symm
        (Projectivization.mk ℂ ![x w, y w] (hxy w)) = G • q w 0 ∧
      (b w : OnePoint ℂ) = G • q w 1 ∧ (c w : OnePoint ℂ) = G • q w 2)
    (hdiff : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z,
      φ w ≠ 0 → d w * φ w = b w - c w) :
    ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, φ w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ i,
        GeneralLinearGroup.mkOfDetNeZero (A w) hd •
          ![(OnePoint.infty : OnePoint ℂ), ↑(s * φ w), ↑(-(s * φ w))] i = q w i := by
  let P w := collisionInterpolationMatrix s (x w) (y w) (b w) (c w) (d w)
  let A w := (G⁻¹ : GL (Fin 2) ℂ).val * P w
  have hcP (i j : Fin 2) :
      ContinuousWithinAt (fun w ↦ P w i j) (closedBall (0 : ℂ) 1) z := by
    have hx := hcont x (by simp)
    have hy := hcont y (by simp)
    have hb := hcont b (by simp)
    have hc := hcont c (by simp)
    have hd := hcont d (by simp)
    fin_cases i <;> fin_cases j <;> dsimp [P, collisionInterpolationMatrix]
    · exact hx.mul hd
    · exact continuousWithinAt_const.mul
        ((hx.mul (hb.add hc)).sub (((continuousWithinAt_const.mul hy).mul hb).mul hc))
    · exact hy.mul hd
    · exact continuousWithinAt_const.mul
        ((continuousWithinAt_const.mul hx).sub (hy.mul (hb.add hc)))
  have haP (hzD : z ∈ ball (0 : ℂ) 1) (i j : Fin 2) :
      AnalyticAt ℂ (fun w ↦ P w i j) z := by
    have hx := han hzD x (by simp)
    have hy := han hzD y (by simp)
    have hb := han hzD b (by simp)
    have hc := han hzD c (by simp)
    have hd := han hzD d (by simp)
    fin_cases i <;> fin_cases j <;> dsimp [P, collisionInterpolationMatrix]
    · exact hx.mul hd
    · exact analyticAt_const.mul
        ((hx.mul (hb.add hc)).sub (((analyticAt_const.mul hy).mul hb).mul hc))
    · exact hy.mul hd
    · exact analyticAt_const.mul ((analyticAt_const.mul hx).sub (hy.mul (hb.add hc)))
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · change ((G⁻¹ : GL (Fin 2) ℂ).val * P z).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero G⁻¹.det_ne_zero hdet
  · exact continuousWithinAt_matrix_mul_two (fun _ _ ↦ continuousWithinAt_const) hcP
  · intro hzD
    exact analyticAt_matrix_mul_two (fun _ _ ↦ analyticAt_const) (haP hzD)
  · filter_upwards [hcoords, hdiff] with w hw hwd
    intro hwn hd i
    have hdP : (P w).det ≠ 0 := by
      change ((G⁻¹ : GL (Fin 2) ℂ).val * P w).det ≠ 0 at hd
      rw [Matrix.det_mul] at hd
      exact (mul_ne_zero_iff.1 hd).2
    have hdn : d w ≠ 0 := by
      intro he
      apply hdP
      simp [P, det_collisionInterpolationMatrix, he]
    have hbn : x w - y w * b w ≠ 0 := by
      intro he
      apply hdP
      simp [P, det_collisionInterpolationMatrix, he]
    have hcn : x w - y w * c w ≠ 0 := by
      intro he
      apply hdP
      simp [P, det_collisionInterpolationMatrix, he]
    have hGL : GeneralLinearGroup.mkOfDetNeZero (A w) hd =
        G⁻¹ * GeneralLinearGroup.mkOfDetNeZero (P w) hdP := by
      apply Units.ext
      rfl
    rw [hGL, mul_smul, inv_smul_eq_iff]
    fin_cases i
    · exact (collisionInterpolationMatrix_smul_infty s _ _ _ _ _ hdn
        (hxy w) hdP).trans hw.1
    · exact (collisionInterpolationMatrix_smul_pos s _ _ _ _ _ (φ w) hs
        (hwd hwn) hcn hdP).trans hw.2.1
    · exact (collisionInterpolationMatrix_smul_neg s _ _ _ _ _ (φ w) hs
        (hwd hwn) hbn hdP).trans hw.2.2

theorem exists_local_interpolation_parameter_away_zero
    (q : ℂ → Fin 3 → OnePoint ℂ)
    (hc : ∀ i, ContinuousOn (fun w ↦ q w i) (closedBall (0 : ℂ) 1))
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w ↦ q w i) (ball 0 1))
    (φ : ℂ → ℂ) (hφ : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) 1))
    (s : ℂ) (hs : s ≠ 0) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hzn : φ z ≠ 0) (hqi : Injective (q z)) :
    ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, φ w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ i,
        GeneralLinearGroup.mkOfDetNeZero (A w) hd •
          ![(OnePoint.infty : OnePoint ℂ), ↑(s * φ w), ↑(-(s * φ w))] i = q w i := by
  obtain ⟨G, hG⟩ := exists_mobius_finite_triple (q z)
  let f (i : Fin 3) (w : ℂ) := G • q w i
  have hfc (i : Fin 3) : ContinuousOn (f i) (closedBall (0 : ℂ) 1) :=
    (continuous_const_smul G).comp_continuousOn (hc i)
  have hfh (i : Fin 3) : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f i) (ball 0 1) := by
    have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun a : OnePoint ℂ ↦ G • a) :=
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := 1) G).mdifferentiable one_ne_zero
    exact h.comp_mdifferentiableOn (hh i)
  have hreg (i : Fin 3) := chart_coordinate_regular (hfc i) (hfh i) hz
    ((0 : ℂ) : OnePoint ℂ) (by simpa [f] using hG i)
  let v (i : Fin 3) (w : ℂ) := OnePoint.affineChart (f i w)
  have hv (i : Fin 3) : (v i z : OnePoint ℂ) = f i z := by
    simpa [v] using OnePoint.affineChart.left_inv (show f i z ∈
      (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source by
        simpa [f] using hG i)
  have hinj : Injective (fun i ↦ v i z) := by
    intro i j hij
    apply hqi
    apply MulAction.injective G
    exact (hv i).symm.trans ((congrArg (fun a : ℂ ↦ (a : OnePoint ℂ)) hij).trans (hv j))
  let x := v 0
  let y : ℂ → ℂ := fun _ ↦ 1
  let b := v 1
  let c := v 2
  let d : ℂ → ℂ := fun w ↦ (b w - c w) / φ w
  have hxy (w : ℂ) : ![x w, y w] ≠ (0 : Fin 2 → ℂ) := by
    intro he
    have he1 := congrFun he 1
    simp [y] at he1
  have hxc := (hreg 0).1
  have hbc := (hreg 1).1
  have hcc := (hreg 2).1
  have hdc : ContinuousWithinAt d (closedBall (0 : ℂ) 1) z :=
    (hbc.sub hcc).div (hφ z hz).continuousAt.continuousWithinAt hzn
  apply local_interpolation_with_parameter q φ s hs G x y b c d hxy
  · intro g hg
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hxc
    · exact continuousWithinAt_const
    · exact hbc
    · exact hcc
    · exact hdc
  · intro hzD g hg
    simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact (hreg 0).2 hzD
    · exact analyticAt_const
    · exact (hreg 1).2 hzD
    · exact (hreg 2).2 hzD
    · exact (((hreg 1).2 hzD).sub ((hreg 2).2 hzD)).div (hφ z hz) hzn
  · rw [det_collisionInterpolationMatrix]
    have h01 := sub_ne_zero.2 (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
    have h02 := sub_ne_zero.2 (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
    have h12 := sub_ne_zero.2 (hinj.ne (by decide : (1 : Fin 3) ≠ 2))
    simpa only [y, one_mul] using
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs)
        (div_ne_zero h12 hzn)) h01) h02
  · have hsrc (i : Fin 3) : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z,
        f i w ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source :=
      (hfc i z hz).eventually ((OnePoint.affineChart :
        OpenPartialHomeomorph (OnePoint ℂ) ℂ).open_source.mem_nhds (by
          simpa [f] using hG i))
    filter_upwards [hsrc 0, hsrc 1, hsrc 2] with w hw0 hw1 hw2
    refine ⟨?_, ?_, ?_⟩
    · simpa [x, y, v] using OnePoint.affineChart.left_inv hw0
    · simpa [b, v] using OnePoint.affineChart.left_inv hw1
    · simpa [c, v] using OnePoint.affineChart.left_inv hw2
  · exact Eventually.of_forall fun w hwn ↦ by
      dsimp [d]
      field_simp

end JainFirst
