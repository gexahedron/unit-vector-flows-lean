module

public import JainFirst.J0ProjectiveLocalLifts
public import Mathlib.Analysis.Analytic.Order
import all JainFirst.J0ProjectiveLocalLifts

/-! Analytic and projective comparisons across finitely many matching collisions. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

/-- Equal finite zero orders give the actual removable divided difference,
with a nonzero value at the common zero. -/
theorem exists_analytic_quotient_of_equal_order {f g : ℂ → ℂ} {z : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hfo : analyticOrderAt f z = m) (hgo : analyticOrderAt g z = m) :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d z ∧ d z ≠ 0 ∧ ∀ᶠ w in 𝓝 z, d w * g w = f w := by
  obtain ⟨a, ha, haz, hfa⟩ := hf.analyticOrderAt_eq_natCast.1 hfo
  obtain ⟨b, hb, hbz, hgb⟩ := hg.analyticOrderAt_eq_natCast.1 hgo
  let d (w : ℂ) := a w / b w
  refine ⟨d, ha.div hb hbz, div_ne_zero haz hbz, ?_⟩
  filter_upwards [hfa, hgb, hb.continuousAt.eventually_ne hbz] with w hwf hwg hwb
  calc
    d w * g w = ((w - z) ^ m) * (a w / b w * b w) := by
      rw [hwg]
      simp only [d, smul_eq_mul]
      ring
    _ = f w := by rw [div_mul_cancel₀ _ hwb, hwf, smul_eq_mul]

/-- Three-point uniqueness glues local matrix representations across
an arbitrary finite set of allowed collisions. -/
theorem exists_projective_comparison_of_finite_collisions
    (b f : ℂ → Fin 3 → OnePoint ℂ) (C : Set ℂ) (hC : C.Finite)
    (hregular : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → Injective (b z) ∧ Injective (f z))
    (hlocal : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ A : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (A z).det ≠ 0 ∧
      (∀ i j, ContinuousWithinAt (fun w ↦ A w i j) (closedBall (0 : ℂ) 1) z) ∧
      (z ∈ ball (0 : ℂ) 1 → ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) ∧
      ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∉ C → ∀ hd : (A w).det ≠ 0,
        ∀ i, GeneralLinearGroup.mkOfDetNeZero (A w) hd • b w i = f w i) :
    ∃ g : ℂ → PGL(2, ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → ∀ i, g z • b z i = f z i) ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
        (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  classical
  choose A hdet hcont hanal hmatch using hlocal
  let g (z : ℂ) : PGL(2, ℂ) :=
    if hz : z ∈ closedBall (0 : ℂ) 1 ∧ z ∈ C then
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (A z hz.1 z) (hdet z hz.1))
    else tripleComparison b f z
  have hmap (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzc : z ∉ C) :
      ∀ i, g z • b z i = f z i := by
    obtain ⟨G, hG, -⟩ := OnePoint.existsUnique_psl_smul_eq_of_injective
      (hregular z hz hzc).1 (hregular z hz hzc).2
    have he : ∃ H : PGL(2, ℂ), ∀ i, H • b z i = f z i :=
      ⟨ProjectiveSpecialLinearGroup.toPGL G, fun i ↦ by
        rw [ProjectiveSpecialLinearGroup.toPGL_smul]
        exact congrFun hG i⟩
    simpa only [g, dite_eq_right (fun h : z ∈ closedBall (0 : ℂ) 1 ∧ z ∈ C ↦ hzc h.2)]
      using tripleComparison_maps he
  refine ⟨g, hmap, holomorphic_innerAut_of_local_matrix_lifts g ?_⟩
  intro z hz
  refine ⟨A z hz, hdet z hz, hcont z hz, hanal z hz, ?_⟩
  have hopen : IsOpen (C \ {z})ᶜ :=
    (hC.subset (sdiff_subset : C \ {z} ⊆ C)).isClosed.isOpen_compl
  have hnear : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] z, w ∈ (C \ {z})ᶜ :=
    nhdsWithin_le_nhds (hopen.mem_nhds (by simp))
  filter_upwards [hmatch z hz, hnear, self_mem_nhdsWithin] with w hw hn hwD
  intro hwd
  by_cases hCw : w ∈ C
  · have he : w = z := by
      by_contra hne
      exact hn ⟨hCw, by simpa only [mem_singleton_iff] using hne⟩
    subst w
    simp only [g, dite_eq_left (show z ∈ closedBall (0 : ℂ) 1 ∧ z ∈ C from ⟨hz, hCw⟩)]
  · apply eq_projective_of_triple (hregular w hwD hCw).1
    intro i
    exact (hmap w hwD hCw i).trans (by simpa using (hw hCw hwd i).symm)

end JainFirst
