module

public import JainFirst.PaperFaithful.Pearl2.DiagonalRadialCoordinates
public import JainFirst.PaperFaithful.Pearl2.DiagonalMassDerivative
import all JainFirst.PaperFaithful.Pearl2.DiagonalRadialCoordinates
import all JainFirst.PaperFaithful.Pearl2.DiagonalMassDerivative
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveMetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual normalization derivative in the pinned Morse chart. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

def radialCoordinates (k : Fin 4) (q : ProjectiveTrine) : Fin 3 → ℝ :=
  radialChart (affineChart k q)

/-- The unit-sphere normalization subtracts the mass-weighted common
rate from the individual homogeneous weights. -/
theorem frozen_radial_hasDerivAt (k : Fin 4) (q : ProjectiveTrine) (hq : q ∈ affineOpen k) :
    HasDerivAt (fun t : ℝ ↦ radialCoordinates k (frozenRateAction t q))
      (fun j ↦ (averageRate q - projectiveRate q (k.succAbove j)) * radialCoordinates k q j) 0 := by
  let z := affineChart k q
  let δ (j : Fin 3) := projectiveRate q k - projectiveRate q (k.succAbove j)
  let r (t : ℝ) (j : Fin 3) := Real.exp (δ j * t) * z j
  let D (t : ℝ) := 1 + ∑ j : Fin 3, (r t j) ^ 2
  let E := ∑ j : Fin 3, δ j * (z j) ^ 2
  let d := chartNorm k q
  have hZ : r 0 = z := by
    ext j
    simp [r]
  have hD₀ : D 0 = d := by simp [D, hZ, d, chartNorm, z]
  have hd : 0 < d := chartNorm_pos k q
  have hE : E = (projectiveRate q k - averageRate q) * d := chart_rate_sum k q hq
  have hr (j : Fin 3) : HasDerivAt (fun t ↦ r t j) (δ j * z j) 0 := by
    have he := ((hasDerivAt_id (0 : ℝ)).const_mul (δ j)).exp
    simpa [r] using he.mul_const (z j)
  have hD : HasDerivAt D (2 * E) 0 := by
    have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ (hr j).pow 2)
    have hh := (hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).add hs
    convert hh using 1
    simp only [E, hZ, Fin.sum_univ_three, zero_add]
    ring
  have hCoord (t : ℝ) : affineChart k (frozenRateAction t q) = r t :=
    funext fun j ↦ frozenRateAction_chart k t q j
  refine hasDerivAt_pi.2 fun j ↦ ?_
  have hFn : (fun t : ℝ ↦ radialCoordinates k (frozenRateAction t q) j) =
      fun t ↦ (r t j) / Real.sqrt (D t) := by
    funext t
    rw [radialCoordinates, hCoord]
    simp [radialChart_apply, D, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hRad : radialCoordinates k q j = z j / Real.sqrt d := by
    have h := congrFun hFn 0
    rwa [frozenRateAction_zero, hZ, hD₀] at h
  rw [hFn]
  have hDn : D 0 ≠ 0 := hD₀.symm ▸ hd.ne'
  have hS : Real.sqrt (D 0) ≠ 0 := (Real.sqrt_pos.2 (hD₀.symm ▸ hd)).ne'
  have ha := (hr j).div (hD.sqrt hDn) hS
  convert ha using 1
  rw [hRad, hD₀, hZ, hE]
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  field_simp [hs]
  rw [Real.sq_sqrt hd.le]
  simp only [δ]
  ring

/-- The manifold derivative in the actual normalized projective chart. -/
theorem adaptiveField_radial (k : Fin 4) (q : ProjectiveTrine) (hq : q ∈ affineOpen k) :
    mfderiv 𝕀 𝕀 (radialCoordinates k) q (adaptiveField q) =
      fun j ↦ (averageRate q - projectiveRate q (k.succAbove j)) * radialCoordinates k q j := by
  have hChart : MDifferentiableAt 𝕀 𝕀 (radialCoordinates k) q :=
    ((contDiff_radialChart.contMDiff.contMDiffAt).comp q
      ((contMDiffOn_affineChart k ∞).contMDiffAt
        ((isOpen_affineOpen k).mem_nhds hq))).mdifferentiableAt (by simp)
  rw [← adaptiveField_chain_at_zero hChart, mfderiv_eq_fderiv,
    (frozen_radial_hasDerivAt k q hq).hasFDerivAt.fderiv]
  simp [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
