module

public import JainFirst.J0DiscStabilizer
public import JainFirst.J0ActionResidue
import all JainFirst.J0ActionFields

/-!
# The action determinant in fixed holomorphic tangent charts

The preferred tangent coordinates at a moving sphere point do not give a continuous
trivialization across infinity. Here the coordinates are read in a fixed tangent chart.
At a simple collision of two sphere coordinates the determinant of the three action
fields has a simple zero in these actual bundle coordinates. This includes collisions
at infinity and paths of the third sphere coordinate through infinity.
-/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold Topology

namespace JainFirst

local notation "Iℂ" => 𝓘(ℂ, ℂ)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The polynomial action fields read in the fixed tangent trivialization at `b`. -/
def projectiveActionChartRow (b x : OnePoint ℂ) : Fin 3 → ℂ :=
  fun j ↦ (trivializationAt ℂ (TangentSpace Iℂ) b
    ⟨x, projectiveActionField j x⟩).2

/-- Simultaneous action evaluation in three fixed holomorphic tangent charts. -/
def projectiveActionChartMatrix (p q : Fin 3 → OnePoint ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i ↦ projectiveActionChartRow (p i) (q i)

private theorem chartRow_coe (b x : ℂ) :
    projectiveActionChartRow (b : OnePoint ℂ) (x : OnePoint ℂ) = ![1, x, x ^ 2] := by
  ext j
  fin_cases j <;> simp [projectiveActionChartRow, OnePoint.trivializationAt_coe_apply_coe,
    projectiveActionField_coe]

private theorem chartRow_infty (x : OnePoint ℂ)
    (hx : x ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source) :
    projectiveActionChartRow OnePoint.infty x =
      ![-(OnePoint.invChart x) ^ 2, -OnePoint.invChart x, -1] := by
  induction x using OnePoint.rec with
  | infty =>
    ext j
    fin_cases j <;> simp [projectiveActionChartRow,
      OnePoint.trivializationAt_infty_apply_infty, projectiveActionField_infty]
  | coe x =>
    have hx0 : x ≠ 0 := by simpa using hx
    ext j
    fin_cases j <;> simp [projectiveActionChartRow,
      OnePoint.trivializationAt_infty_apply_coe hx0, projectiveActionField_coe]
    all_goals field_simp

private theorem chartRow_affine (b : ℂ) (x : OnePoint ℂ)
    (hx : x ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source) :
    projectiveActionChartRow (b : OnePoint ℂ) x =
      ![1, OnePoint.affineChart x, (OnePoint.affineChart x) ^ 2] := by
  induction x using OnePoint.rec with
  | infty => simp at hx
  | coe x => simpa using chartRow_coe b x

/-- At the centre of its fixed tangent chart, action evaluation agrees with the
preferred tangent coordinate used to define the action fields. -/
theorem projectiveActionChartRow_self (b : OnePoint ℂ) :
    projectiveActionChartRow b b = fun j ↦ projectiveActionField j b := by
  induction b using OnePoint.rec with
  | infty =>
    ext j
    exact OnePoint.trivializationAt_infty_apply_infty _
  | coe b =>
    ext j
    exact OnePoint.trivializationAt_coe_apply_coe b b _

private theorem det_chartMatrix_affine (b c : ℂ) (q : Fin 3 → OnePoint ℂ)
    (hq : ∀ i, q i ∈ (OnePoint.affineChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source) :
    (projectiveActionChartMatrix ![(b : OnePoint ℂ), b, c] q).det =
      (OnePoint.affineChart (q 1) - OnePoint.affineChart (q 0)) *
        (OnePoint.affineChart (q 2) - OnePoint.affineChart (q 0)) *
        (OnePoint.affineChart (q 2) - OnePoint.affineChart (q 1)) := by
  have hr : projectiveActionChartMatrix ![(b : OnePoint ℂ), b, c] q =
      ![![1, OnePoint.affineChart (q 0), (OnePoint.affineChart (q 0)) ^ 2],
        ![1, OnePoint.affineChart (q 1), (OnePoint.affineChart (q 1)) ^ 2],
        ![1, OnePoint.affineChart (q 2), (OnePoint.affineChart (q 2)) ^ 2]] := by
    ext i j
    fin_cases i <;> exact congrFun (chartRow_affine _ _ (hq _)) j
  rw [hr]
  simp [Matrix.det_fin_three]
  ring

private theorem det_chartMatrix_affine_infty (b : ℂ) (q : Fin 3 → OnePoint ℂ)
    (h0 : q 0 ∈ (OnePoint.affineChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source)
    (h1 : q 1 ∈ (OnePoint.affineChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source)
    (h2 : q 2 ∈ (OnePoint.invChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source) :
    (projectiveActionChartMatrix ![(b : OnePoint ℂ), b, OnePoint.infty] q).det =
      (OnePoint.affineChart (q 1) - OnePoint.affineChart (q 0)) *
        (-(1 - OnePoint.affineChart (q 0) * OnePoint.invChart (q 2)) *
          (1 - OnePoint.affineChart (q 1) * OnePoint.invChart (q 2))) := by
  have hr : projectiveActionChartMatrix ![(b : OnePoint ℂ), b, OnePoint.infty] q =
      ![![1, OnePoint.affineChart (q 0), (OnePoint.affineChart (q 0)) ^ 2],
        ![1, OnePoint.affineChart (q 1), (OnePoint.affineChart (q 1)) ^ 2],
        ![-(OnePoint.invChart (q 2)) ^ 2, -OnePoint.invChart (q 2), -1]] := by
    ext i j
    fin_cases i
    · exact congrFun (chartRow_affine _ _ h0) j
    · exact congrFun (chartRow_affine _ _ h1) j
    · exact congrFun (chartRow_infty _ h2) j
  rw [hr]
  simp [Matrix.det_fin_three]
  ring

private theorem det_chartMatrix_infty_affine (c : ℂ) (q : Fin 3 → OnePoint ℂ)
    (h0 : q 0 ∈ (OnePoint.invChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source)
    (h1 : q 1 ∈ (OnePoint.invChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source)
    (h2 : q 2 ∈ (OnePoint.affineChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source) :
    (projectiveActionChartMatrix ![OnePoint.infty, OnePoint.infty, (c : OnePoint ℂ)] q).det =
      (OnePoint.invChart (q 1) - OnePoint.invChart (q 0)) *
        (-(1 - OnePoint.invChart (q 0) * OnePoint.affineChart (q 2)) *
          (1 - OnePoint.invChart (q 1) * OnePoint.affineChart (q 2))) := by
  have hr : projectiveActionChartMatrix ![OnePoint.infty, OnePoint.infty, (c : OnePoint ℂ)]
      q = ![![-(OnePoint.invChart (q 0)) ^ 2, -OnePoint.invChart (q 0), -1],
        ![-(OnePoint.invChart (q 1)) ^ 2, -OnePoint.invChart (q 1), -1],
        ![1, OnePoint.affineChart (q 2), (OnePoint.affineChart (q 2)) ^ 2]] := by
    ext i j
    fin_cases i
    · exact congrFun (chartRow_infty _ h0) j
    · exact congrFun (chartRow_infty _ h1) j
    · exact congrFun (chartRow_affine _ _ h2) j
  rw [hr]
  simp [Matrix.det_fin_three]
  ring

private theorem deriv_mul_ne_zero {d h : ℂ → ℂ} {a : ℂ}
    (hd : DifferentiableAt ℂ d a) (hh : DifferentiableAt ℂ h a)
    (hd0 : d a = 0) (hd1 : deriv d a ≠ 0) (hh0 : h a ≠ 0) :
    deriv (fun z ↦ d z * h z) a ≠ 0 := by
  change deriv (d * h) a ≠ 0
  rw [deriv_mul hd hh, hd0, zero_mul, add_zero]
  exact mul_ne_zero hd1 hh0

/-- At a simple coincidence of two sphere paths, with the third point distinct,
the determinant of actual action sections in fixed tangent trivializations has
nonzero derivative. The first two rows use the same chart at their collision. -/
theorem deriv_det_projectiveActionChartMatrix_ne_zero
    {f g h : ℂ → OnePoint ℂ} {a : ℂ}
    (hf : MDifferentiableAt Iℂ Iℂ f a) (hg : MDifferentiableAt Iℂ Iℂ g a)
    (hh : MDifferentiableAt Iℂ Iℂ h a) (hfg : f a = g a) (hfh : f a ≠ h a)
    (hsimple : deriv (fun z ↦ chartAt ℂ (f a) (g z) - chartAt ℂ (f a) (f z)) a ≠ 0) :
    deriv (fun z ↦ (projectiveActionChartMatrix ![f a, f a, h a]
      ![f z, g z, h z]).det) a ≠ 0 := by
  have chart_diff {v : ℂ → OnePoint ℂ} (hv : MDifferentiableAt Iℂ Iℂ v a)
      {b : OnePoint ℂ} (hb : v a ∈ (chartAt ℂ b).source) :
      DifferentiableAt ℂ (fun z ↦ chartAt ℂ b (v z)) a :=
    ((mdifferentiableAt_atlas (chart_mem_atlas ℂ b) hb).comp a hv).differentiableAt
  have fsrc : ∀ᶠ z in 𝓝 a, f z ∈ (chartAt ℂ (f a)).source :=
    hf.continuousAt.preimage_mem_nhds ((chartAt ℂ (f a)).open_source.mem_nhds
      (mem_chart_source ℂ (f a)))
  have gsrc : ∀ᶠ z in 𝓝 a, g z ∈ (chartAt ℂ (f a)).source :=
    hg.continuousAt.preimage_mem_nhds ((chartAt ℂ (f a)).open_source.mem_nhds
      (hfg ▸ mem_chart_source ℂ (f a)))
  have hsrc : ∀ᶠ z in 𝓝 a, h z ∈ (chartAt ℂ (h a)).source :=
    hh.continuousAt.preimage_mem_nhds ((chartAt ℂ (h a)).open_source.mem_nhds
      (mem_chart_source ℂ (h a)))
  have hfd := chart_diff hf (mem_chart_source ℂ (f a))
  have hgd := chart_diff hg (b := f a) (by rw [← hfg]; exact mem_chart_source ℂ (f a))
  have hhd := chart_diff hh (mem_chart_source ℂ (h a))
  generalize hb : f a = b at *
  generalize hc : h a = c at *
  induction b using OnePoint.rec with
  | coe b =>
    simp only [OnePoint.chartAt_coe] at fsrc gsrc hfd hgd hsimple
    induction c using OnePoint.rec with
    | coe c =>
      simp only [OnePoint.chartAt_coe] at hsrc hhd
      have he : (fun z ↦ (projectiveActionChartMatrix
          ![(b : OnePoint ℂ), b, (c : OnePoint ℂ)] ![f z, g z, h z]).det) =ᶠ[𝓝 a]
          (fun z ↦ (OnePoint.affineChart (g z) - OnePoint.affineChart (f z)) *
            ((OnePoint.affineChart (h z) - OnePoint.affineChart (f z)) *
              (OnePoint.affineChart (h z) - OnePoint.affineChart (g z)))) := by
        filter_upwards [fsrc, gsrc, hsrc] with z hz0 hz1 hz2
        simpa [mul_assoc] using det_chartMatrix_affine b c ![f z, g z, h z]
          (fun i ↦ by fin_cases i <;> assumption)
      rw [he.deriv_eq]
      apply deriv_mul_ne_zero (hgd.sub hfd) ((hhd.sub hfd).mul (hhd.sub hgd))
        (by simp [← hfg, hb]) hsimple
      have hbc : c ≠ b := fun he ↦ hfh (by rw [he])
      simpa [hb, hc, ← hfg] using mul_ne_zero (sub_ne_zero.2 hbc) (sub_ne_zero.2 hbc)
    | infty =>
      simp only [OnePoint.chartAt_infty] at hsrc hhd
      have he : (fun z ↦ (projectiveActionChartMatrix
          ![(b : OnePoint ℂ), b, OnePoint.infty] ![f z, g z, h z]).det) =ᶠ[𝓝 a]
          (fun z ↦ (OnePoint.affineChart (g z) - OnePoint.affineChart (f z)) *
            (-(1 - OnePoint.affineChart (f z) * OnePoint.invChart (h z)) *
              (1 - OnePoint.affineChart (g z) * OnePoint.invChart (h z)))) := by
        filter_upwards [fsrc, gsrc, hsrc] with z hz0 hz1 hz2
        exact det_chartMatrix_affine_infty b _ hz0 hz1 hz2
      rw [he.deriv_eq]
      apply deriv_mul_ne_zero (hgd.sub hfd)
        ((differentiableAt_const (1 : ℂ) |>.sub (hfd.mul hhd)).neg.mul
          (differentiableAt_const (1 : ℂ) |>.sub (hgd.mul hhd)))
        (by simp [← hfg, hb]) hsimple
      simp [hb, hc]
  | infty =>
    simp only [OnePoint.chartAt_infty] at fsrc gsrc hfd hgd hsimple
    induction c using OnePoint.rec with
    | infty => exact False.elim (hfh rfl)
    | coe c =>
      simp only [OnePoint.chartAt_coe] at hsrc hhd
      have he : (fun z ↦ (projectiveActionChartMatrix
          ![OnePoint.infty, OnePoint.infty, (c : OnePoint ℂ)]
          ![f z, g z, h z]).det) =ᶠ[𝓝 a]
          (fun z ↦ (OnePoint.invChart (g z) - OnePoint.invChart (f z)) *
            (-(1 - OnePoint.invChart (f z) * OnePoint.affineChart (h z)) *
              (1 - OnePoint.invChart (g z) * OnePoint.affineChart (h z)))) := by
        filter_upwards [fsrc, gsrc, hsrc] with z hz0 hz1 hz2
        exact det_chartMatrix_infty_affine c _ hz0 hz1 hz2
      rw [he.deriv_eq]
      apply deriv_mul_ne_zero (hgd.sub hfd)
        ((differentiableAt_const (1 : ℂ) |>.sub (hfd.mul hhd)).neg.mul
          (differentiableAt_const (1 : ℂ) |>.sub (hgd.mul hhd)))
        (by simp [← hfg, hb]) hsimple
      simp [hb, hc, ← hfg]

/-- In any fixed tangent charts containing the values at an interior point, the
action coefficients pulled back by holomorphic sphere paths are analytic there. -/
theorem analyticAt_projectiveActionChartMatrix (p : Fin 3 → OnePoint ℂ)
    (q : Fin 3 → ℂ → OnePoint ℂ)
    (hq : ∀ i, MDifferentiableOn Iℂ Iℂ (q i) (ball 0 1))
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hp : ∀ i, q i a ∈ (chartAt ℂ (p i)).source) (i j : Fin 3) :
    AnalyticAt ℂ (fun z ↦ projectiveActionChartMatrix p (fun k ↦ q k z) i j) a := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.2
  have hcont := ((hq i a ha).mdifferentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
  filter_upwards [isOpen_ball.mem_nhds ha,
    hcont.preimage_mem_nhds ((chartAt ℂ (p i)).open_source.mem_nhds (hp i))] with z hz hzp
  have hqz := (hq i z hz).mdifferentiableAt (isOpen_ball.mem_nhds hz)
  have hfield := (holomorphic_projectiveActionField j (q i z)).comp z hqz
  let e := trivializationAt ℂ (TangentSpace Iℂ) (p i)
  have hmem : (⟨q i z, projectiveActionField j (q i z)⟩ :
      TangentBundle Iℂ (OnePoint ℂ)) ∈ e.source := by
    simpa [e, TangentBundle.trivializationAt_source] using hzp
  exact ((e.mdifferentiableAt_totalSpace_iff Iℂ
    (fun w : ℂ ↦ (⟨q i w, projectiveActionField j (q i w)⟩ :
      TangentBundle Iℂ (OnePoint ℂ))) hmem).1 hfield).2.differentiableAt

namespace TrineHolomorphicDisc

/-- Action evaluation near a collision, with the complementary sphere pair first
and in one common tangent chart. The remaining row uses its own fixed chart. -/
def collisionActionChartMatrix (u : TrineHolomorphicDisc) (i : Fin 3) (a z : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  projectiveActionChartMatrix
    ![(u.diagonalFactors i a).1, (u.diagonalFactors i a).1, u.sphereFactor i a]
    ![(u.diagonalFactors i z).1, (u.diagonalFactors i z).2, u.sphereFactor i z]

/-- Every Maslov-two triangle disc has a simple action determinant in actual fixed
holomorphic tangent charts at its unique diagonal collision, including infinity.
No continuity of the moving preferred-coordinate action matrix is asserted. -/
theorem maslovTwo_simple_actionDet_in_fixed_charts (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 2) :
    ∃ (i : Fin 3) (a : ℂ), u.relClass = trineDiagonalBasis i ∧ a ∈ ball 0 1 ∧
      u.diagonalPoints i = {a} ∧ u.diagonalMultiplicity i a = 1 ∧
      (u.collisionActionChartMatrix i a a).det = 0 ∧
      deriv (fun z ↦ (u.collisionActionChartMatrix i a z).det) a ≠ 0 ∧
      (∀ j k, AnalyticAt ℂ (fun z ↦ u.collisionActionChartMatrix i a z j k) a) ∧
      Module.finrank ℂ (u.collisionActionChartMatrix i a a).mulVecLin.ker ≤ 1 := by
  obtain ⟨i, a, hB, ha, hi, hm, hj⟩ := u.maslovTwo_unique_simple_collision hμ
  have hai : a ∈ u.diagonalPoints i := hi.symm ▸ mem_singleton a
  have hni : i + 1 ≠ i := by fin_cases i <;> decide
  have hne : (u.diagonalFactors i a).1 ≠ u.sphereFactor i a := by
    intro he
    have hc : a ∈ u.diagonalPoints (i + 1) := by
      refine ⟨ha, ?_⟩
      have he' := hai.2.symm.trans he
      fin_cases i <;> simpa [diagonalFactors, sphereFactor] using he'
    rw [hj _ hni] at hc
    exact hc
  have hpair : MDifferentiableOn Iℂ (ModelWithCorners.prod Iℂ Iℂ)
      (u.diagonalFactors i) (ball 0 1) := by
    intro z hz
    have h := u.holomorphic z hz
    fin_cases i
    · exact h.snd
    · exact h.snd.snd.prodMk h.fst
    · exact h.fst.prodMk h.snd.fst
  have hhol : ∀ j : Fin 3, MDifferentiableOn Iℂ Iℂ
      (fun z ↦ ![(u.diagonalFactors i z).1, (u.diagonalFactors i z).2,
        u.sphereFactor i z] j) (ball 0 1) := by
    intro j
    fin_cases j
    · exact fun z hz ↦ (hpair z hz).fst
    · exact fun z hz ↦ (hpair z hz).snd
    · exact u.holomorphic_sphereFactor i
  have h0 := ((hpair a ha).mdifferentiableAt (isOpen_ball.mem_nhds ha)).fst
  have h1 := ((hpair a ha).mdifferentiableAt (isOpen_ball.mem_nhds ha)).snd
  have h2 := (u.holomorphic_sphereFactor i a ha).mdifferentiableAt
    (isOpen_ball.mem_nhds ha)
  refine ⟨i, a, hB, ha, hi, hm, ?_, ?_, ?_, ?_⟩
  · apply Matrix.det_zero_of_row_eq (show (0 : Fin 3) ≠ 1 by decide)
    simp only [collisionActionChartMatrix, projectiveActionChartMatrix,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← hai.2]
  · unfold collisionActionChartMatrix
    exact deriv_det_projectiveActionChartMatrix_ne_zero
      (f := fun z ↦ (u.diagonalFactors i z).1)
      (g := fun z ↦ (u.diagonalFactors i z).2) (h := u.sphereFactor i)
      h0 h1 h2 hai.2 hne
      (u.deriv_diagonalDifference_ne_zero_of_multiplicity_one hai hm)
  · intro j k
    unfold collisionActionChartMatrix
    apply analyticAt_projectiveActionChartMatrix
      ![(u.diagonalFactors i a).1, (u.diagonalFactors i a).1, u.sphereFactor i a]
      (fun t z ↦ ![(u.diagonalFactors i z).1, (u.diagonalFactors i z).2,
        u.sphereFactor i z] t) hhol ha ?_ j k
    intro t
    fin_cases t
    · exact mem_chart_source ℂ _
    · change (u.diagonalFactors i a).2 ∈ (chartAt ℂ (u.diagonalFactors i a).1).source
      rw [← hai.2]
      exact mem_chart_source ℂ _
    · exact mem_chart_source ℂ _
  · have he : u.collisionActionChartMatrix i a a = projectiveActionMatrix
        ![(u.diagonalFactors i a).1, (u.diagonalFactors i a).2, u.sphereFactor i a] := by
      rw [collisionActionChartMatrix, ← hai.2]
      ext j k
      exact congrFun (projectiveActionChartRow_self _) k
    rw [he]
    exact finrank_ker_projectiveActionMatrix_le_one _ (i := 0) (j := 2) hne

end TrineHolomorphicDisc

end JainFirst
