module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighLocalFlow
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighMatching

/-! The literal finite-dimensional matching residual near a high string. -/

public noncomputable section

open Filter Function Matrix Projectivization Set TauCeti
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private theorem lowerPoint_continuous (i : Fin 3) (hi : axisA i ≠ 0) : Continuous (lowerPoint i) := by
  let χ (r : ℝ) : Fin 3 → ℝ := ![r / axisA i, lowerSlope i, axisB i / axisA i]
  have hχ : Continuous χ := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_id.div_const _
    · exact continuous_const
    · exact continuous_const
  apply ((continuous_affineChart_symm (K := ℝ) (2 : Fin 4)).comp hχ).congr
  intro r
  have hq : lowerPoint i r ∈ (affineChart (K := ℝ) (2 : Fin 4)).source := by
    simpa only [affineChart_source] using (lower_pivot_two i r).2 hi
  change (affineChart (K := ℝ) (2 : Fin 4)).symm (χ r) = lowerPoint i r
  have hχr : χ r = affineChart (2 : Fin 4) (lowerPoint i r) := (lower_chart i r).symm
  rw [hχr]
  exact (affineChart (K := ℝ) (2 : Fin 4)).left_inv hq

/-- Actual matching residual in physical coordinates, ordered by the lower
phase, duration and upper phase. The output chart has homogeneous pivot two. -/
def actualHighResidual (i j : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let a := affineChart (2 : Fin 4) (adaptiveFlow p.2.1 (lowerPoint i p.1))
  let b := affineChart (2 : Fin 4) (upperPoint j p.2.2)
  (a 0 - b 0, a 1 - b 1, a 2 - b 2)

/-- Real equations for the local actual two-disc matching. -/
def explicitHighResidual (i j : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp (2 * p.2.1) * (p.1 / axisA i) + 1,
    Real.exp p.2.1 * lowerSlope i - upperSlope j,
    Real.exp (-p.2.1) * (axisB i / axisA i) - (p.2.2 - axisA j) / axisB j)

theorem Match.actualHighResidual_eventuallyEq {i j : Fin 3} (a : Match i j) :
    actualHighResidual i j =ᶠ[𝓝 (a.lowerPhase, a.duration.val, a.upperPhase)] explicitHighResidual i j := by
  let e (p : ℝ × ℝ × ℝ) := (lowerPoint i p.1, p.2.1)
  have he : Continuous e := ((lowerPoint_continuous i a.axisA_ne_zero).comp continuous_fst).prodMk
    continuous_snd.fst
  have hAt : Tendsto e (𝓝 (a.lowerPhase, a.duration.val, a.upperPhase))
      (𝓝 (lowerPoint i a.lowerPhase, a.duration.val)) := he.continuousAt
  have h := hAt.eventually a.eventually_actual_endpoint_eq
  filter_upwards [h] with p hp
  change adaptiveFlow p.2.1 (lowerPoint i p.1) = diagonalFlow p.2.1 (lowerPoint i p.1) at hp
  rw [actualHighResidual, hp, upper_chart]
  have hd (k : Fin 3) := diagonalFlow_chart (2 : Fin 4) p.2.1 (lowerPoint i p.1) k
  simp only [lower_chart] at hd
  have h0 := hd 0
  have h1 := hd 1
  have h3 := hd 2
  norm_num [weight, Fin.succAbove] at h0 h1 h3
  simp [h0, h1, h3, explicitHighResidual]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
