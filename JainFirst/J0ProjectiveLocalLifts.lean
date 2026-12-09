module

public import JainFirst.J0ProjectiveMatrixRigidity
public import JainFirst.J0ProjectiveInterpolation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FixedPoints
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Gluing local projective matrix realizations on the disc

Three-point rigidity makes local interpolation matrices agree projectively.
Consequently their conjugation coefficients glue. A matrix realization at the
collision determines the value there, while the other local realizations supply
holomorphy in the interior and continuity at the boundary.
-/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem eq_projective_of_triple {b : Fin 3 → OnePoint ℂ}
    (hb : Injective b) {g h : PGL(2, ℂ)} (he : ∀ i, g • b i = h • b i) : g = h := by
  apply ProjGenLinGroup.eq_of_forall_smul_eq (S := range b)
  · rintro _ ⟨i, rfl⟩
    exact he i
  · simpa using hb.encard_range.ge

private def tripleComparison (b f : ℂ → Fin 3 → OnePoint ℂ) (z : ℂ) : PGL(2, ℂ) := by
  classical
  exact if h : ∃ g : PGL(2, ℂ), ∀ i, g • b z i = f z i then h.choose else 1

private theorem tripleComparison_maps {b f : ℂ → Fin 3 → OnePoint ℂ} {z : ℂ}
    (h : ∃ g : PGL(2, ℂ), ∀ i, g • b z i = f z i) :
    ∀ i, tripleComparison b f z • b z i = f z i := by
  classical
  simpa only [tripleComparison, dite_eq_left h] using h.choose_spec

/-- Local invertible matrix realizations give holomorphic projective conjugation
coefficients. This statement has no global matrix-lift hypothesis. -/
theorem holomorphic_innerAut_of_local_matrix_lifts (g : ℂ → PGL(2, ℂ))
    (hlift : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (A z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, ∀ hd : (A w).det ≠ 0,
        g w = ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (A w) hd)) :
    ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
      (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  intro X i j
  have he (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
        (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
        (A z).det ≠ 0 ∧
        (fun w ↦ ProjGenLinGroup.innerAut (g w) X i j) =ᶠ[
          𝓝[closedBall (0 : ℂ) 1] z] (fun w ↦ (A w * X * (A w)⁻¹) i j) := by
    obtain ⟨A, hd, hc, ha, hrep⟩ := hlift z hz
    have hdet : ContinuousWithinAt (fun w ↦ (A w).det) (closedBall (0 : ℂ) 1) z := by
      simp only [Matrix.det_fin_two]
      exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
    refine ⟨A, hc, ha, hd, ?_⟩
    filter_upwards [hrep, hdet.eventually_ne hd] with w hw hwd
    rw [hw hwd, ProjGenLinGroup.innerAut_mk, GeneralLinearGroup.innerAut_apply,
      GeneralLinearGroup.coe_inv]
    rfl
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨A, -, ha, hd, heq⟩ := he z (ball_subset_closedBall hz)
    have hn : closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    rw [nhdsWithin_eq_nhds.2 hn] at heq
    have hdif := (analyticAt_matrix_conjugation_two (ha hz) hd X i j).differentiableAt
    exact (hdif.congr_of_eventuallyEq heq).differentiableWithinAt
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    intro z hz
    obtain ⟨A, hc, -, hd, heq⟩ := he z hz
    have hcon := continuousWithinAt_matrix_conjugation_two hc hd X i j
    exact hcon.congr_of_eventuallyEq_of_mem heq hz

/-- A collision matrix and compatible local interpolation matrices produce an
actual global projective comparison. Their scalar normalizations can differ.
The local matching hypotheses concern only the punctured closed source disc. -/
theorem exists_projective_comparison_of_local_interpolation
    (b f : ℂ → Fin 3 → OnePoint ℂ)
    (hb : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → Injective (b z))
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → Injective (f z))
    (A₀ : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (hA₀ : (A₀ 0).det ≠ 0)
    (ha₀ : ∀ i j, AnalyticAt ℂ (fun z ↦ A₀ z i j) 0)
    (hm₀ : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] 0, z ≠ 0 →
      ∀ hd : (A₀ z).det ≠ 0, ∀ i,
        GeneralLinearGroup.mkOfDetNeZero (A₀ z) hd • b z i = f z i)
    (hlocal : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 →
      ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (A z).det ≠ 0 ∧
        (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
        (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
        ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ≠ 0 → ∀ hd : (A w).det ≠ 0,
          ∀ i, GeneralLinearGroup.mkOfDetNeZero (A w) hd • b w i = f w i) :
    ∃ g : ℂ → PGL(2, ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → ∀ i, g z • b z i = f z i) ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
        (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  classical
  let g := Function.update (tripleComparison b f) 0
    (ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (A₀ 0) hA₀))
  have hmap (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzn : z ≠ 0) :
      ∀ i, g z • b z i = f z i := by
    obtain ⟨G, hG, -⟩ := OnePoint.existsUnique_psl_smul_eq_of_injective
      (hb z hz hzn) (hf z hz hzn)
    have he : ∃ G : PGL(2, ℂ), ∀ i, G • b z i = f z i :=
      ⟨ProjectiveSpecialLinearGroup.toPGL G, fun i ↦ by
        rw [ProjectiveSpecialLinearGroup.toPGL_smul]
        exact congrFun hG i⟩
    simpa only [g, Function.update_of_ne hzn] using tripleComparison_maps he
  have huniq (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzn : z ≠ 0)
      (G : GL (Fin 2) ℂ) (hG : ∀ i, G • b z i = f z i) :
      g z = ProjGenLinGroup.mk G := by
    exact eq_projective_of_triple (hb z hz hzn) (fun i ↦
      (hmap z hz hzn i).trans (by simpa using (hG i).symm))
  refine ⟨g, hmap, holomorphic_innerAut_of_local_matrix_lifts g ?_⟩
  intro z hz
  by_cases hzn : z = 0
  · subst z
    refine ⟨A₀, hA₀, fun i j ↦ (ha₀ i j).continuousAt.continuousWithinAt,
      fun _ ↦ ha₀, ?_⟩
    filter_upwards [hm₀, self_mem_nhdsWithin] with w hw hwD
    intro hd
    by_cases hwn : w = 0
    · subst w
      simp only [g, Function.update_self]
    · exact huniq w hwD hwn _ (hw hwn hd)
  · obtain ⟨A, hd, hc, ha, hm⟩ := hlocal z hz hzn
    refine ⟨A, hd, hc, ha, ?_⟩
    filter_upwards [hm, self_mem_nhdsWithin,
      continuousWithinAt_id.eventually_ne hzn] with w hw hwD hwn
    intro hwd
    exact huniq w hwD hwn _ (hw hwn hwd)

end JainFirst
