module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourComparisonGlue
public import JainFirst.PaperFaithful.Pearl2.MaslovFourDiagonalBlaschke
public import JainFirst.J0TriangleProjectiveIsolation
import all JainFirst.J0TriangleComparisonConstruction
import all JainFirst.J0TriangleProjectiveIsolation
import all JainFirst.TrineHolomorphicDisc

/-! The actual holomorphic comparison when diagonal support has one label. -/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

theorem exists_holomorphic_comparison_of_single_diagonal (u : TrineHolomorphicDisc)
    (havoid : ∀ i : Fin 3, i ≠ 0 → u.diagonalPoints i = ∅) :
    ∃ g : ℂ → PGL(2, ℂ),
      (∀ z ∈ closedBall (0 : ℂ) 1, z ∉ u.diagonalPoints 0 → ∀ i,
        g z • TrineHolomorphicDisc.explicit.sphereFactor i (u.diagonalBlaschke 0 z) = u.sphereFactor i z) ∧
      ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) i j, DiffContOnCl ℂ
        (fun z ↦ ProjGenLinGroup.innerAut (g z) X i j) (ball 0 1) := by
  have hc (i : Fin 3) : ContinuousOn (u.sphereFactor i) (closedBall (0 : ℂ) 1) := by
    fin_cases i
    · exact u.continuousOn.fst
    · exact u.continuousOn.snd.fst
    · exact u.continuousOn.snd.snd
  have hreg (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzc : z ∉ u.diagonalPoints 0) :
      Injective (fun i ↦ u.sphereFactor i z) := by
    have hd : (u.actionMatrix z).det ≠ 0 := by
      intro hd
      by_cases ho : z ∈ ball (0 : ℂ) 1
      · obtain ⟨i, hi⟩ := (u.det_actionMatrix_eq_zero_iff ho).1 hd
        by_cases h : i = 0
        · exact hzc (h ▸ hi)
        · rw [havoid i h] at hi
          exact hi
      · have hb : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
          (le_antisymm (mem_closedBall_zero_iff.1 hz) (le_of_not_gt fun h ↦ ho (mem_ball_zero_iff.2 h)))
        exact u.det_actionMatrix_boundary_ne_zero ⟨z, hb⟩ hd
    obtain ⟨h01, h02, h12⟩ := (det_projectiveActionMatrix_ne_zero_iff _).1 hd
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hcol (z : ℂ) (hz : z ∈ u.diagonalPoints 0) : z ∈ ball (0 : ℂ) 1 ∧
      u.sphereFactor 1 z = u.sphereFactor 2 z ∧ u.sphereFactor 0 z ≠ u.sphereFactor 1 z ∧
      ∃ m : ℕ, analyticOrderAt (u.diagonalBlaschke 0) z = m ∧
        analyticOrderAt (fun w ↦ chartAt ℂ (u.sphereFactor 1 z) (u.sphereFactor 2 w) -
          chartAt ℂ (u.sphereFactor 1 z) (u.sphereFactor 1 w)) z = m := by
    refine ⟨hz.1, hz.2, ?_, u.diagonalMultiplicity 0 z, u.diagonalBlaschke_order_eq 0 hz, ?_⟩
    · intro he
      have hm : z ∈ u.diagonalPoints 2 := ⟨hz.1, he⟩
      rw [havoid 2 (by decide)] at hm
      exact hm
    · exact u.diagonalDifference_order_eq 0 hz
  simpa only [TrineHolomorphicDisc.explicit, TrineHolomorphicDisc.sphereFactor, trineDisc]
    using exists_holomorphic_comparison_of_parameter (fun z i ↦ u.sphereFactor i z) hc u.holomorphic_sphereFactor
      (u.diagonalBlaschke 0) (u.diagonalBlaschke_analytic 0) trineDiscScale trineDiscScale_ne_zero
      (u.diagonalPoints 0) (u.finite_diagonalPoints 0)
      (fun _ hz ↦ u.diagonalBlaschke_zero_iff 0 (mem_closedBall_zero_iff.1 hz)) hreg hcol

end JainFirst.TrineHolomorphicDisc
