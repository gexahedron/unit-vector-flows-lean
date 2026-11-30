module

public import JainFirst.PaperFaithful.Pearl2.DiagonalRadialDerivative
import all JainFirst.PaperFaithful.Pearl2.DiagonalRadialCoordinates
import all JainFirst.PaperFaithful.Pearl2.DiagonalRadialDerivative
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveRates
import all JainFirst.PaperFaithful.Pearl2.DiagonalMassDerivative
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveMetric
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-! The specified projective field's actual adapted Morse datum. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

private theorem weight_injective : Injective weight :=
  (Nat.strictMono_cast.comp Fin.val_strictMono).injective

private def fullChart (k : Fin 4) : MorseChart (Fin 3 → ℝ) rp3Function (coordinateLine k) :=
  projectiveMomentMorseChart (fun _i hi ↦ weight_injective.ne hi)

private theorem fullChart_source (k : Fin 4) : (fullChart k).toChart.source = affineOpen k :=
  projectiveMomentMorseChart_source (fun _i hi ↦ weight_injective.ne hi)

private theorem axis_mass (k : Fin 4) : projectiveMass (coordinateLine k) k = 1 := by
  have hA : coordinateLine k ∈ affineOpen k := by simp [coordinateLine]
  rw [(chart_masses k _ hA).1]
  simp [chartNorm, coordinateLine]

private theorem averageRate_of_near_axis (q : ProjectiveTrine) {k : Fin 4}
    (hq : 201 / 202 ≤ projectiveMass q k) : averageRate q = 0 := by
  unfold averageRate
  simp_rw [projectiveRate_near_axis q hq, mul_comm (projectiveMass q _)]
  have hn : projectiveMass q k ≠ 0 := (by linarith only [hq] : 0 < projectiveMass q k).ne'
  exact axisRate_weighted_sum (projectiveMass q) k hn

private theorem near_axis_nonpivot_rate (q : ProjectiveTrine) {k : Fin 4}
    (hq : 201 / 202 ≤ projectiveMass q k) (j : Fin 3) :
    projectiveRate q (k.succAbove j) =
      if weight k < weight (k.succAbove j) then 1 else -1 := by
  rw [projectiveRate_near_axis q hq]
  have hk : k.succAbove j ≠ k := Fin.succAbove_ne _ _
  simp only [axisRate, ite_eq_right hk, sub_zero]
  by_cases h : k < k.succAbove j
  · have hw : weight k < weight (k.succAbove j) := by
      unfold weight
      exact_mod_cast h
    simp [signRate, h, hw, not_lt_of_ge h.le]
  · have hj : k.succAbove j < k := lt_of_le_of_ne (le_of_not_gt h) hk
    have hw : weight (k.succAbove j) < weight k := by
      unfold weight
      exact_mod_cast hj
    simp [signRate, hj, not_lt_of_ge hw.le]

theorem adaptiveField_adapted : IsAdaptedPseudoGradient rp3Function adaptiveField := by
  refine ⟨adaptiveField_contMDiff, adaptiveField_mvfderiv_lt_zero, ?_⟩
  intro q hq
  have hcrit := mem_criticalPoints_iff_mfderiv_eq_zero.2 hq
  rw [rp3_criticalPoints] at hcrit
  obtain ⟨k, rfl⟩ := hcrit
  let U : Set ProjectiveTrine := {q | (201 / 202 : ℝ) < projectiveMass q k}
  have hU : IsOpen U := isOpen_lt continuous_const (projectiveMass_contMDiff k).continuous
  have hAxis : coordinateLine k ∈ U := by
    change (201 / 202 : ℝ) < projectiveMass (coordinateLine k) k
    rw [axis_mass]
    norm_num
  let φ := (fullChart k).restr hU hAxis
  refine ⟨φ, fun y hy ↦ ?_⟩
  have hyU : y ∈ (fullChart k).toChart.source ∩ U := by
    simpa only [φ, MorseChart.restr_source] using hy
  have hAff : y ∈ affineOpen k := fullChart_source k ▸ hyU.1
  have hMass : 201 / 202 ≤ projectiveMass y k := (show (201 / 202 : ℝ) < projectiveMass y k from hyU.2).le
  have hφ : (φ.toChart : ProjectiveTrine → Fin 3 → ℝ) = radialCoordinates k := by
    funext p
    simp only [φ, MorseChart.restr_toChart, OpenPartialHomeomorph.restr_apply, fullChart,
      projectiveMomentMorseChart_toChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      coe_affineOpenPartialHomeomorph, radialCoordinates]
  rw [hφ, adaptiveField_radial _ _ hAff, averageRate_of_near_axis _ hMass]
  ext i
  let j : Fin 3 := finCongr (Module.finrank_fin_fun ℝ) i
  have hWeight : φ.weight i = if weight k < weight (k.succAbove j) then 1 else -1 := by
    rw [show φ.weight = (fullChart k).weight from MorseChart.restr_weight _ _ _]
    exact projectiveMomentMorseChart_weight (fun _i hi ↦ weight_injective.ne hi) i
  have hCoord (z : Fin 3 → ℝ) :
      φ.coord z i = projectiveMomentScale weight k j * z j := by
    rw [show φ.coord = (fullChart k).coord from MorseChart.restr_coord _ _ _]
    exact projectiveMomentCoord_apply (fun _i hi ↦ weight_injective.ne hi) z i
  rw [hCoord, hCoord, hWeight]
  change projectiveMomentScale weight k j *
      ((0 - projectiveRate y (k.succAbove j)) * radialCoordinates k y j) =
    -((if weight k < weight (k.succAbove j) then 1 else -1) *
      (projectiveMomentScale weight k j * radialCoordinates k y j))
  rw [near_axis_nonpivot_rate y hMass j]
  ring

/-- The actual complete flow of the specified smooth adapted field. -/
@[expose] def adaptiveFlow : Flow ℝ ProjectiveTrine := adaptiveField_adapted.flow

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
