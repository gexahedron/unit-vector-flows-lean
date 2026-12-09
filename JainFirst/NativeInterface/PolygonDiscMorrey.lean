module

public import JainFirst.Floer.PolygonCalculus
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A fixed closed-disc Morrey bound, used only on compactly supported cuts
of the original cylindrical polygon fields. -/

public noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Control closed-disc values by genuine Euclidean first jets on the open
disc. The same estimate covers its whole boundary circle by continuity. -/
theorem exists_enorm_le_disc_eLpNorm {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {f : ℂ → V}, ContDiffOn ℝ 1 f Floer.openDisc →
      ContinuousOn f Floer.closedDisc → ∀ z ∈ Floer.closedDisc,
      ‖f z‖ₑ ≤ C * (eLpNorm f p (volume.restrict Floer.openDisc) +
        eLpNorm (fderiv ℝ f) p (volume.restrict Floer.openDisc)) := by
  have hd : (finrank ℝ ℂ : ℝ≥0) < p := by simpa using hp
  let U : Set ℂ := Floer.openDisc
  have hU : IsOpen U := isOpen_ball
  have hU₀ : (0 : ℂ) ∈ U := mem_ball_self one_pos
  have hVol : volume U ≠ 0 := hU.measure_ne_zero _ ⟨0, hU₀⟩
  have hVolFin : volume U ≠ ∞ :=
    ((measure_mono (ball_subset_closedBall : U ⊆ Floer.closedDisc)).trans_lt
      (isCompact_closedBall (0 : ℂ) 1).measure_lt_top).ne
  let A : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ finrank ℝ ℂ / finrank ℝ ℂ) / volume U *
    ENNReal.ofReal ((finrank ℝ ℂ * volume.real (ball (0 : ℂ) 1) *
      (p - 1) / (p - finrank ℝ ℂ)) ^ (1 - 1 / (p : ℝ)) *
      (2 : ℝ) ^ (1 - finrank ℝ ℂ / (p : ℝ)))
  let B : ℝ≥0∞ := (volume U) ^ (-(p : ℝ)⁻¹)
  have hA : A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.ofReal_ne_top hVol)
    ENNReal.ofReal_ne_top
  have hB : B ≠ ∞ := by
    dsimp only [B]
    exact ENNReal.rpow_ne_top_of_ne_zero hVol hVolFin
  refine ⟨(max A B).toNNReal, fun {f} hf hfc z hz ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ne_of_lt (max_lt hA.lt_top hB.lt_top))]
  have hint (q : ℂ) (hq : q ∈ U) :
      ‖f q‖ₑ ≤ max A B * (eLpNorm f p (volume.restrict U) +
        eLpNorm (fderiv ℝ f) p (volume.restrict U)) := by
    have hstar := (convex_ball (0 : ℂ) 1).starConvex hq
    have hball : U ⊆ closedBall q 2 := by
      intro w hw
      rw [mem_closedBall]
      exact (dist_triangle w 0 q).trans (by
        rw [dist_comm 0 q]
        simpa only [one_add_one_eq_two] using
          add_le_add (le_of_lt (mem_ball.1 hw)) (le_of_lt (mem_ball.1 hq)))
    have hpot := enorm_sub_setAverage_le_of_starConvex_of_finrank_lt
      (μ := volume) hU hf hstar hball subset_rfl hVol hd
    have havg := enorm_setAverage_le (f := f) (mu := volume) (s := U) (p := p)
      (by exact_mod_cast (show (1 : ℝ≥0) ≤ p from (by norm_num : (1 : ℝ≥0) ≤ 2).trans hp.le))
      ENNReal.coe_ne_top
    calc
      ‖f q‖ₑ = ‖(f q - ⨍ w in U, f w) + ⨍ w in U, f w‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖f q - ⨍ w in U, f w‖ₑ + ‖⨍ w in U, f w‖ₑ := eNorm_add_le _ _
      _ ≤ A * eLpNorm (fderiv ℝ f) p (volume.restrict U) +
          B * eLpNorm f p (volume.restrict U) := add_le_add hpot havg
      _ ≤ max A B * eLpNorm (fderiv ℝ f) p (volume.restrict U) +
          max A B * eLpNorm f p (volume.restrict U) :=
        add_le_add (mul_le_mul_left (le_max_left A B) _) (mul_le_mul_left (le_max_right A B) _)
      _ = max A B * (eLpNorm f p (volume.restrict U) +
          eLpNorm (fderiv ℝ f) p (volume.restrict U)) := by ring
  have hcl : z ∈ closure U := by rwa [show U = ball (0 : ℂ) 1 from rfl, closure_ball 0 one_ne_zero]
  exact ContinuousWithinAt.closure_le hcl
    ((continuous_eNorm.continuousAt.comp_continuousWithinAt (hfc z hz)).mono ball_subset_closedBall)
    continuousWithinAt_const hint

end JainFirst.NativeInterface
