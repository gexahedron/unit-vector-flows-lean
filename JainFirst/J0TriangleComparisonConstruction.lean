module

public import JainFirst.J0ProjectiveLocalLifts
public import JainFirst.J0ActionCharts
import all JainFirst.J0ProjectiveInterpolation
import all JainFirst.J0ActionFields
import all Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Local matrix coordinates for triangle comparisons

Fixed projective charts supply local affine coordinates for the colliding factors.
The remaining factor can use either homogeneous coordinate chart. This keeps the
interpolation construction valid when a factor takes the value infinity.
-/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem chart_coordinate_regular {f : ℂ → OnePoint ℂ}
    (hc : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hh : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (ball 0 1))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) (p : OnePoint ℂ)
    (hp : f z ∈ (chartAt ℂ p).source) :
    ContinuousWithinAt (fun w ↦ chartAt ℂ p (f w)) (closedBall (0 : ℂ) 1) z ∧
      (z ∈ ball (0 : ℂ) 1 → AnalyticAt ℂ (fun w ↦ chartAt ℂ p (f w)) z) := by
  have hchart : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ p) (f z) :=
    mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hp
  have hcont := hchart.continuousAt
  refine ⟨hcont.comp_continuousWithinAt (hc z hz), ?_⟩
  intro hzD
  apply Complex.analyticAt_iff_eventually_differentiableAt.2
  have hfc := ((hh z hzD).mdifferentiableAt (isOpen_ball.mem_nhds hzD)).continuousAt
  filter_upwards [isOpen_ball.mem_nhds hzD,
    hfc.preimage_mem_nhds ((chartAt ℂ p).open_source.mem_nhds hp)] with w hw hwp
  exact ((mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hwp).comp w
    ((hh w hw).mdifferentiableAt (isOpen_ball.mem_nhds hw))).differentiableAt

/-- A sphere-valued holomorphic map has a local homogeneous lift in either of its
two fixed charts, with continuous coefficients up to the source boundary. -/
theorem exists_local_homogeneous_lift {f : ℂ → OnePoint ℂ}
    (hc : ContinuousOn f (closedBall (0 : ℂ) 1))
    (hh : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (ball 0 1))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ∃ x y : ℂ → ℂ,
      (∀ w, ![x w, y w] ≠ (0 : Fin 2 → ℂ)) ∧
      ContinuousWithinAt x (closedBall (0 : ℂ) 1) z ∧
      ContinuousWithinAt y (closedBall (0 : ℂ) 1) z ∧
      (z ∈ ball (0 : ℂ) 1 → AnalyticAt ℂ x z ∧ AnalyticAt ℂ y z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, ∀ hxy : ![x w, y w] ≠ 0,
        (OnePoint.equivProjectivization ℂ).symm
          (Projectivization.mk ℂ ![x w, y w] hxy) = f w := by
  generalize hp : f z = p
  induction p using OnePoint.rec with
  | coe a =>
    have hsrc : f z ∈ (chartAt ℂ (a : OnePoint ℂ)).source := by simp [hp]
    obtain ⟨hcont, han⟩ := chart_coordinate_regular hc hh hz (a : OnePoint ℂ) hsrc
    have hxy (w : ℂ) : ![OnePoint.affineChart (f w), 1] ≠ (0 : Fin 2 → ℂ) := by
      intro h
      have he := congrFun h 1
      simp at he
    refine ⟨fun w ↦ OnePoint.affineChart (f w), fun _ ↦ 1, hxy,
      by simpa using hcont, continuousWithinAt_const,
      fun h ↦ ⟨by simpa using han h, analyticAt_const⟩, ?_⟩
    have hs : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z,
        f w ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source :=
      (hc z hz).eventually ((OnePoint.affineChart :
        OpenPartialHomeomorph (OnePoint ℂ) ℂ).open_source.mem_nhds (by simp [hp]))
    filter_upwards [hs] with w hw
    intro hxy'
    simpa using (OnePoint.affineChart.left_inv hw)
  | infty =>
    have hsrc : f z ∈ (chartAt ℂ (OnePoint.infty : OnePoint ℂ)).source := by simp [hp]
    obtain ⟨hcont, han⟩ := chart_coordinate_regular hc hh hz OnePoint.infty hsrc
    have hxy (w : ℂ) : ![1, OnePoint.invChart (f w)] ≠ (0 : Fin 2 → ℂ) := by
      intro h
      have he := congrFun h 0
      simp at he
    refine ⟨fun _ ↦ 1, fun w ↦ OnePoint.invChart (f w), hxy,
      continuousWithinAt_const, by simpa using hcont,
      fun h ↦ ⟨analyticAt_const, by simpa using han h⟩, ?_⟩
    have hs : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z,
        f w ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source :=
      (hc z hz).eventually ((OnePoint.invChart :
        OpenPartialHomeomorph (OnePoint ℂ) ℂ).open_source.mem_nhds (by simp [hp]))
    filter_upwards [hs] with w hw
    intro hxy'
    rw [OnePoint.equivProjectivization_symm_apply_mk]
    dsimp
    by_cases hy : OnePoint.invChart (f w) = 0
    · simpa [hy] using (OnePoint.invChart.left_inv hw)
    · simpa [hy, OnePoint.invChart_symm_of_ne_zero hy] using
        (OnePoint.invChart.left_inv hw)

/-- A finite triple on the sphere is contained in the affine chart of a suitable
fixed Möbius transformation. The same chart works in a neighbourhood of that triple. -/
theorem exists_mobius_finite_triple (q : Fin 3 → OnePoint ℂ) :
    ∃ G : GL (Fin 2) ℂ, ∀ i, G • q i ≠ OnePoint.infty := by
  let S : Set ℂ := {OnePoint.affineChart (q 0), OnePoint.affineChart (q 1),
    OnePoint.affineChart (q 2)}
  have hS : S.Finite := by simp [S]
  obtain ⟨t, ht⟩ := hS.exists_notMem
  let G : GL (Fin 2) ℂ := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -t] (by simp)
  refine ⟨G, fun i ↦ ?_⟩
  have hit : OnePoint.affineChart (q i) ≠ t := by
    intro he
    apply ht
    rw [← he]
    fin_cases i <;> simp [S]
  generalize he : q i = p at *
  induction p using OnePoint.rec with
  | infty => simp [G, OnePoint.smul_infty_eq_ite, GeneralLinearGroup.mkOfDetNeZero]
  | coe a =>
    have hat : a - t ≠ 0 := by simpa [sub_eq_zero] using hit
    rw [OnePoint.smul_some_eq_ite]
    change (if (1 : ℂ) * a + -t = 0 then (OnePoint.infty : OnePoint ℂ)
      else ((((0 : ℂ) * a + 1) / (1 * a + -t)) : OnePoint ℂ)) ≠ OnePoint.infty
    simp [← sub_eq_add_neg, hat]

private theorem local_interpolation_of_coordinates
    (q : ℂ → Fin 3 → OnePoint ℂ) (s : ℂ) (hs : s ≠ 0)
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
      w ≠ 0 → d w * w = b w - c w) :
    ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ i,
        GeneralLinearGroup.mkOfDetNeZero (A w) hd •
          ![(OnePoint.infty : OnePoint ℂ), ↑(s * w), ↑(-(s * w))] i = q w i := by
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
    · exact (collisionInterpolationMatrix_smul_pos s _ _ _ _ _ w hs
        (hwd hwn) hcn hdP).trans hw.2.1
    · exact (collisionInterpolationMatrix_smul_neg s _ _ _ _ _ w hs
        (hwd hwn) hbn hdP).trans hw.2.2

/-- Away from the collision, every holomorphic triple of distinct sphere points
has a local invertible interpolation matrix, continuous up to the source boundary. -/
theorem exists_local_interpolation_away_zero
    (q : ℂ → Fin 3 → OnePoint ℂ)
    (hc : ∀ i, ContinuousOn (fun w ↦ q w i) (closedBall (0 : ℂ) 1))
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w ↦ q w i) (ball 0 1))
    (s : ℂ) (hs : s ≠ 0) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hzn : z ≠ 0) (hqi : Injective (q z)) :
    ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ i,
        GeneralLinearGroup.mkOfDetNeZero (A w) hd •
          ![(OnePoint.infty : OnePoint ℂ), ↑(s * w), ↑(-(s * w))] i = q w i := by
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
  let d : ℂ → ℂ := fun w ↦ (b w - c w) / w
  have hxy (w : ℂ) : ![x w, y w] ≠ (0 : Fin 2 → ℂ) := by
    intro he
    have he1 := congrFun he 1
    simp [y] at he1
  have hxc := (hreg 0).1
  have hbc := (hreg 1).1
  have hcc := (hreg 2).1
  have hdc : ContinuousWithinAt d (closedBall (0 : ℂ) 1) z :=
    (hbc.sub hcc).div continuousWithinAt_id hzn
  apply local_interpolation_of_coordinates q s hs G x y b c d hxy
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
    · exact (((hreg 1).2 hzD).sub ((hreg 2).2 hzD)).div analyticAt_id hzn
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

private theorem chart_as_mobius (p : OnePoint ℂ) :
    ∃ G : GL (Fin 2) ℂ, ∀ x ∈ (chartAt ℂ p).source,
      G • x = ((chartAt ℂ p x : ℂ) : OnePoint ℂ) := by
  induction p using OnePoint.rec with
  | coe a =>
    refine ⟨1, fun x hx ↦ ?_⟩
    simpa using (OnePoint.affineChart.left_inv hx).symm
  | infty =>
    let G : GL (Fin 2) ℂ :=
      GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
    have hGG : G * G = 1 := by
      apply Units.ext
      change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨G, fun x hx ↦ ?_⟩
    have hl : G • ((OnePoint.invChart x : ℂ) : OnePoint ℂ) = x := by
      rw [← OnePoint.invChart_symm_eq_smul]
      exact OnePoint.invChart.left_inv hx
    have he := congrArg (fun t : OnePoint ℂ ↦ G • t) hl
    rw [← mul_smul, hGG, one_smul] at he
    exact he.symm

/-- At a simple collision, the divided difference gives a local analytic,
invertible comparison matrix. The first factor can be infinite in this chart. -/
theorem exists_local_interpolation_at_simple_collision
    (q : ℂ → Fin 3 → OnePoint ℂ)
    (hc : ∀ i, ContinuousOn (fun w ↦ q w i) (closedBall (0 : ℂ) 1))
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w ↦ q w i) (ball 0 1))
    (s : ℂ) (hs : s ≠ 0) (hcollision : q 0 1 = q 0 2)
    (hthird : q 0 0 ≠ q 0 1)
    (hsimple : deriv (fun w ↦ chartAt ℂ (q 0 1) (q w 2) -
      chartAt ℂ (q 0 1) (q w 1)) 0 ≠ 0) :
    ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A 0).det ≠ 0 ∧
      (∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) 0) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] 0, w ≠ 0 → ∀ hd : (A w).det ≠ 0, ∀ i,
        GeneralLinearGroup.mkOfDetNeZero (A w) hd •
          ![(OnePoint.infty : OnePoint ℂ), ↑(s * w), ↑(-(s * w))] i = q w i := by
  let p := q 0 1
  obtain ⟨G, hG⟩ := chart_as_mobius p
  let b (w : ℂ) := chartAt ℂ p (q w 1)
  let c (w : ℂ) := chartAt ℂ p (q w 2)
  have hb := (chart_coordinate_regular (hc 1) (hh 1) (z := 0) (by simp) p
    (mem_chart_source ℂ _)).2 (by simp)
  have hc' := (chart_coordinate_regular (hc 2) (hh 2) (z := 0) (by simp) p
    (by rw [← hcollision]; exact mem_chart_source ℂ _)).2 (by simp)
  have hbc : b 0 = c 0 := congrArg (chartAt ℂ p) hcollision
  have hsbc : deriv (fun w ↦ b w - c w) 0 ≠ 0 := by
    have he : (fun w ↦ b w - c w) = fun w ↦ -(c w - b w) := by
      funext w
      ring
    rw [he, deriv.fun_neg]
    exact neg_ne_zero.2 hsimple
  have hpc : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] 0,
      (b w : OnePoint ℂ) = G • q w 1 ∧ (c w : OnePoint ℂ) = G • q w 2 := by
    have hsrc₁ := (hc 1 0 (by simp)).eventually
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ _))
    have hsrc₂ := (hc 2 0 (by simp)).eventually
      ((chartAt ℂ p).open_source.mem_nhds
        (show q 0 2 ∈ (chartAt ℂ p).source by
          rw [← hcollision]; exact mem_chart_source ℂ _))
    filter_upwards [hsrc₁, hsrc₂] with w hw1 hw2
    exact ⟨(hG _ hw1).symm, (hG _ hw2).symm⟩
  let f (w : ℂ) := G • q w 0
  have hfc : ContinuousOn f (closedBall (0 : ℂ) 1) :=
    (continuous_const_smul G).comp_continuousOn (hc 0)
  have hfh : MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (ball 0 1) := by
    have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun a : OnePoint ℂ ↦ G • a) :=
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := 1) G).mdifferentiable one_ne_zero
    exact h.comp_mdifferentiableOn (hh 0)
  obtain ⟨x, y, hxy, -, -, haxy, hxyrep⟩ :=
    exists_local_homogeneous_lift hfc hfh (z := 0) (by simp)
  obtain ⟨hx, hy⟩ := haxy (by simp)
  have hxy0 := mem_of_mem_nhdsWithin (by simp : (0 : ℂ) ∈ closedBall 0 1) hxyrep
  have hpc0 := mem_of_mem_nhdsWithin (by simp : (0 : ℂ) ∈ closedBall 0 1) hpc
  have hxb : x 0 - y 0 * b 0 ≠ 0 := by
    apply (homogeneous_point_ne_coe_iff _ _ _ (hxy 0)).1
    rw [hxy0 (hxy 0), hpc0.1]
    exact (MulAction.injective G).ne hthird
  let d := dslope (fun w ↦ b w - c w) 0
  have hd := analyticAt_dslope_complex (hb.sub hc')
  obtain ⟨A, hAd, -, hAa, hAm⟩ := local_interpolation_of_coordinates q s hs G
    x y b c d hxy (fun g hg ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact hx.continuousAt.continuousWithinAt
      · exact hy.continuousAt.continuousWithinAt
      · exact hb.continuousAt.continuousWithinAt
      · exact hc'.continuousAt.continuousWithinAt
      · exact hd.continuousAt.continuousWithinAt)
    (fun _ g hg ↦ by
      simp only [mem_insert_iff, mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hb
      · exact hc'
      · exact hd)
    (by
      change (repairedCollisionInterpolation s x y b c 0).det ≠ 0
      exact det_repairedCollisionInterpolation_zero_ne_zero s x y b c hs hbc hsbc hxb)
    (by
      filter_upwards [hxyrep, hpc] with w hw1 hw2
      exact ⟨hw1 (hxy w), hw2⟩)
    (Eventually.of_forall fun w hwn ↦ repairedCollisionInterpolation_difference b c hbc hwn)
  exact ⟨A, hAd, hAa (by simp), hAm⟩

/-- A triple with one simple collision has a holomorphic projective comparison
with the explicit affine triple. This constructs and glues all local realizations. -/
theorem exists_holomorphic_comparison_of_simple_collision
    (q : ℂ → Fin 3 → OnePoint ℂ)
    (hc : ∀ i, ContinuousOn (fun w ↦ q w i) (closedBall (0 : ℂ) 1))
    (hh : ∀ i, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun w ↦ q w i) (ball 0 1))
    (s : ℂ) (hs : s ≠ 0)
    (hqi : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → Injective (q z))
    (hcollision : q 0 1 = q 0 2) (hthird : q 0 0 ≠ q 0 1)
    (hsimple : deriv (fun w ↦ chartAt ℂ (q 0 1) (q w 2) -
      chartAt ℂ (q 0 1) (q w 1)) 0 ≠ 0) :
    ∃ g : ℂ → PGL(2, ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → ∀ i,
        g z • ![(OnePoint.infty : OnePoint ℂ), ↑(s * z), ↑(-(s * z))] i = q z i) ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
        (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  obtain ⟨A, hd, ha, hm⟩ := exists_local_interpolation_at_simple_collision
    q hc hh s hs hcollision hthird hsimple
  apply exists_projective_comparison_of_local_interpolation
    (fun z ↦ ![(OnePoint.infty : OnePoint ℂ), ↑(s * z), ↑(-(s * z))]) q
    (fun z _ hzn ↦ ?_) hqi A hd ha hm
    (fun z hz hzn ↦ exists_local_interpolation_away_zero q hc hh s hs hz hzn
      (hqi z hz hzn))
  have hn : s * z ≠ -(s * z) := by
    intro he
    have hzero : (2 : ℂ) * (s * z) = 0 := by linear_combination he
    exact (mul_ne_zero (by norm_num) (mul_ne_zero hs hzn)) hzero
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

/-- Every class-zero triangle disc whose collision is at zero admits the actual
holomorphic projective comparison used by the rigidity theorem. -/
theorem TrineHolomorphicDisc.exists_holomorphic_comparison_of_basis_normalized
    (u : TrineHolomorphicDisc) (hB : u.relClass = trineDiagonalBasis 0)
    (hn : u.diagonalPoints 0 = {0}) :
    ∃ g : ℂ → PGL(2, ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → ∀ i,
        g z • TrineHolomorphicDisc.explicit.sphereFactor i z = u.sphereFactor i z) ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
        (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  have h0 : 0 ∈ u.diagonalPoints 0 := hn.symm ▸ mem_singleton 0
  have hcollision : u.sphereFactor 1 0 = u.sphereFactor 2 0 := h0.2
  have hthird : u.sphereFactor 0 0 ≠ u.sphereFactor 1 0 := by
    intro he
    have hm : 0 ∈ u.diagonalPoints 2 := ⟨by simp, he⟩
    rw [u.diagonalPoints_eq_empty_of_basis hB (by decide : (2 : Fin 3) ≠ 0)] at hm
    exact hm
  obtain ⟨a, ha, hmul, hea⟩ := u.exists_unique_simple_diagonalPoint_of_basis hB
  have ha0 : a = 0 := by simpa [hn] using ha
  subst a
  have hs := u.deriv_diagonalDifference_ne_zero_of_multiplicity_one ha hmul
  have hsimple : deriv (fun w ↦ chartAt ℂ (u.sphereFactor 1 0) (u.sphereFactor 2 w) -
      chartAt ℂ (u.sphereFactor 1 0) (u.sphereFactor 1 w)) 0 ≠ 0 := hs
  obtain ⟨i, a, -, -, -, he⟩ := u.maslovTwo_unique_singular_actionMatrix
    (by rw [hB, trineRelativeMaslov_diagonalBasis])
  have ha0 : a = 0 := ((he 0 (by simp)).1
    ((u.det_actionMatrix_eq_zero_iff (by simp)).2 ⟨0, h0⟩)).symm
  have hqi (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzn : z ≠ 0) :
      Injective (fun i ↦ u.sphereFactor i z) := by
    have hd : (u.actionMatrix z).det ≠ 0 := by
      intro hd
      exact hzn ((he z hz).1 hd |>.trans ha0)
    obtain ⟨h01, h02, h12⟩ := (det_projectiveActionMatrix_ne_zero_iff _).1 hd
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hc (i : Fin 3) : ContinuousOn (u.sphereFactor i) (closedBall (0 : ℂ) 1) := by
    fin_cases i
    · exact u.continuousOn.fst
    · exact u.continuousOn.snd.fst
    · exact u.continuousOn.snd.snd
  simpa only [TrineHolomorphicDisc.explicit, TrineHolomorphicDisc.sphereFactor, trineDisc]
    using exists_holomorphic_comparison_of_simple_collision
      (fun z i ↦ u.sphereFactor i z) hc u.holomorphic_sphereFactor
      trineDiscScale trineDiscScale_ne_zero hqi hcollision hthird hsimple

end JainFirst
