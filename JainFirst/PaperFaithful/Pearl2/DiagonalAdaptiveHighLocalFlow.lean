module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighMatching
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighCorridor
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighIntegralCurves

/-! The actual flow near each of the three high matching segments. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem HighCorridor.mass_lt {q : ProjectiveTrine} (h : HighCorridor q) (k : Fin 4) :
    projectiveMass q k < 100 / 101 := by
  let P := projectiveMass q
  have hp (k) := projectiveMass_nonneg q k
  have hsum := projectiveMass_sum q
  have hh (i : Fin 4) (j : Fin 4) (hne : i ≠ j) : P i + P j ≤ 1 := by
    have he : P i + P j ≤ ∑ l, P l := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ ↦ hp l)
    exact he.trans_eq hsum
  have h0 : P 0 = (affineChart (2 : Fin 4) q (0 : Fin 3)) ^ 2 * P 2 := mass_chart_ratio q h.pivot 0
  have h1 : P 1 = (affineChart (2 : Fin 4) q (1 : Fin 3)) ^ 2 * P 2 := mass_chart_ratio q h.pivot 1
  have h3 : P 3 = (affineChart (2 : Fin 4) q (2 : Fin 3)) ^ 2 * P 2 := mass_chart_ratio q h.pivot 2
  have hlow : (1 / 9 : ℝ) ≤ (affineChart (2 : Fin 4) q (1 : Fin 3)) ^ 2 := by
    nlinarith only [h.one_lower, sq_nonneg (affineChart (2 : Fin 4) q (1 : Fin 3) - 1 / 3)]
  have hhigh : (affineChart (2 : Fin 4) q (1 : Fin 3)) ^ 2 ≤ 25 := by
    have hprod := mul_nonneg (sub_nonneg.2 h.one_upper) (by linarith only [h.one_lower] :
      0 ≤ 5 + affineChart (2 : Fin 4) q (1 : Fin 3))
    nlinarith only [hprod]
  have hl := mul_le_mul_of_nonneg_right hlow (hp 2)
  have hu := mul_le_mul_of_nonneg_right hhigh (hp 2)
  rw [← h1] at hl hu
  have h₂ : P 2 ≤ 9 / 10 := by linarith only [hl, hh 1 2 (by decide)]
  have h₁ : P 1 ≤ 25 / 26 := by linarith only [hu, hh 1 2 (by decide)]
  have h₀ : P 0 ≤ P 2 := by
    rw [h0]
    apply mul_le_of_le_one_left (hp 2)
    have he : (affineChart (2 : Fin 4) q (0 : Fin 3)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      sq_le_sq.2 (by simpa only [abs_one] using h.zero_bound)
    simpa only [one_pow] using he
  have h₃ : P 3 ≤ P 2 := by
    rw [h3]
    apply mul_le_of_le_one_left (hp 2)
    have he : (affineChart (2 : Fin 4) q (2 : Fin 3)) ^ 2 ≤ (1 : ℝ) ^ 2 :=
      sq_le_sq.2 (by simpa only [abs_one] using h.three_bound)
    simpa only [one_pow] using he
  fin_cases k
  · exact (h₀.trans h₂).trans_lt (by norm_num)
  · exact h₁.trans_lt (by norm_num)
  · exact h₂.trans_lt (by norm_num)
  · exact (h₃.trans h₂).trans_lt (by norm_num)

/-- On an open neighborhood of a counted match's initial point and time,
the actual complete adapted endpoint map agrees with the diagonal action. -/
theorem Match.eventually_actual_endpoint_eq {i j : Fin 3} (a : Match i j) :
    ∀ᶠ qt : ProjectiveTrine × ℝ in 𝓝 (lowerPoint i a.lowerPhase, a.duration.val),
      adaptiveFlow qt.2 qt.1 = diagonalFlow qt.2 qt.1 := by
  let q := lowerPoint i a.lowerPhase
  let T := a.duration.val
  let U : Set ProjectiveTrine := {p | ∀ k : Fin 4, projectiveMass p k < (100 / 101 : ℝ)}
  have hU : IsOpen U := by
    have he : U = ⋂ k : Fin 4, {p | projectiveMass p k < (100 / 101 : ℝ)} := by
      ext p
      simp only [U, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt (projectiveMass_contMDiff k).continuous continuous_const
  let g (x : ℝ × (ProjectiveTrine × ℝ)) := diagonalFlow (x.1 * x.2.2) x.2.1
  have hg : Continuous g := (diagonalFlow.cont').comp
    ((continuous_fst.mul continuous_snd.snd).prodMk continuous_snd.fst)
  have hTube : Icc (0 : ℝ) 1 ×ˢ {(q, T)} ⊆ g ⁻¹' U := by
    rintro ⟨u, p⟩ ⟨hu, hp⟩
    obtain rfl : p = (q, T) := hp
    exact (a.diagonalPath_corridor (t := u * T)
      ⟨mul_nonneg hu.1 a.duration.property.le, by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hu.2 a.duration.property.le⟩).mass_lt
  obtain ⟨V, W, _, hW, hVsub, hWsub, hVW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton (hU.preimage hg) hTube
  have hT : ∀ᶠ qt : ProjectiveTrine × ℝ in 𝓝 (q, T), 0 < qt.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds a.duration.property)
  filter_upwards [hW.mem_nhds (hWsub (mem_singleton (q, T))), hT] with qt hqt ht
  have hPath (t : ℝ) (hs : t ∈ Icc 0 qt.2) : diagonalFlow t qt.1 ∈ U := by
    have huv : t / qt.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs.1 ht.le, (div_le_one₀ ht).2 hs.2⟩
    have he : g (t / qt.2, qt) ∈ U := hVW ⟨hVsub huv, hqt⟩
    simpa only [g, div_mul_cancel₀ _ ht.ne'] using he
  have hInt : IsMIntegralCurveOn (fun t : ℝ ↦ diagonalFlow t qt.1) adaptiveField (Icc 0 qt.2) := by
    intro t hs
    exact (diagonalPath_velocity_at _ _ (fun k ↦ (hPath t hs k).le)).hasMFDerivWithinAt
  have heq := hInt.eqOn_of_isPreconnected
    ((adaptiveField_adapted.isMIntegralCurve_flow qt.1).isMIntegralCurveOn (Icc 0 qt.2))
    isPreconnected_Icc (left_mem_Icc.2 ht.le)
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (adaptiveField_contMDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffAt)
    (by simp only [Flow.map_zero_apply])
  exact (heq (right_mem_Icc.2 ht.le)).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
