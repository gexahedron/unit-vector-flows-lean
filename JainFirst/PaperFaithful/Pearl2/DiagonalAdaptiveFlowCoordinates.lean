module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMorse
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveReflections
public import JainFirst.PaperFaithful.Pearl2.DiagonalAffineDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Exact affine coordinate equations for the actual complete adapted flow. -/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

/-- Actual complete trajectories preserve all the homogeneous coordinate
hyperplanes and their complements. -/
theorem adaptiveFlow_affineOpen (k : Fin 4) (q : ProjectiveTrine) (t : ℝ) :
    adaptiveFlow t q ∈ affineOpen k ↔ q ∈ affineOpen k := by
  have hkeep {x : ProjectiveTrine} (hx : x ∉ affineOpen k) (time : ℝ) :
      adaptiveFlow time x ∉ affineOpen k :=
    projectiveFlow_not_mem_affineOpen adaptiveField_adapted k
      (adaptiveField_reflection k) (rp3_coordinateLine_critical k) hx time
  refine ⟨fun h ↦ not_not.mp (fun hn ↦ hkeep hn t h), fun h ↦ ?_⟩
  by_contra hn
  have he := hkeep hn (-t)
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at he
  exact he h

theorem adaptiveFlow_affine_hasDerivAt (k : Fin 4) (q : ProjectiveTrine)
    (hq : q ∈ affineOpen k) (t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ affineChart k (adaptiveFlow s q) j)
      ((projectiveRate (adaptiveFlow t q) k -
          projectiveRate (adaptiveFlow t q) (k.succAbove j)) *
        affineChart k (adaptiveFlow t q) j) t := by
  let p := adaptiveFlow t q
  have hp : p ∈ affineOpen k := (adaptiveFlow_affineOpen k q t).2 hq
  have hChart : MDifferentiableAt 𝕀 𝕀 (affineChart k) p :=
    ((contMDiffOn_affineChart k ∞).contMDiffAt
      ((isOpen_affineOpen k).mem_nhds hp)).mdifferentiableAt (by simp)
  have hFlow : HasMFDerivAt 𝓘(ℝ) 𝕀 (fun s : ℝ ↦ adaptiveFlow s q) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (adaptiveField p)) :=
    adaptiveField_adapted.isMIntegralCurve_flow q t
  have hd := (hChart.hasMFDerivAt.comp t hFlow).hasFDerivAt.hasDerivAt
  have hVel : HasDerivAt (fun s : ℝ ↦ affineChart k (adaptiveFlow s q))
      (fun j ↦ (projectiveRate p k - projectiveRate p (k.succAbove j)) * affineChart k p j) t := by
    let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := mfderiv 𝕀 𝕀 (affineChart k) p
    let v : Fin 3 → ℝ := adaptiveField p
    have he : (A ∘SL ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 1 =
        fun j ↦ (projectiveRate p k - projectiveRate p (k.succAbove j)) * affineChart k p j := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      exact adaptiveField_affine k p hp
    rw [← he]
    exact hd
  exact hasDerivAt_pi.1 hVel j

theorem adaptiveFlow_square_deriv (k : Fin 4) (q : ProjectiveTrine)
    (hq : q ∈ affineOpen k) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (affineChart k (adaptiveFlow s q) j) ^ 2)
      (2 * (projectiveRate (adaptiveFlow t q) k -
        projectiveRate (adaptiveFlow t q) (k.succAbove j)) *
        (affineChart k (adaptiveFlow t q) j) ^ 2) t := by
  have h := (adaptiveFlow_affine_hasDerivAt k q hq t j).pow 2
  convert h using 1
  simp
  ring

theorem adaptiveFlow_square_mono (k : Fin 4) (q : ProjectiveTrine)
    (hq : q ∈ affineOpen k) (j : Fin 3) (hj : k.succAbove j ≤ k) :
    Monotone (fun t : ℝ ↦ (affineChart k (adaptiveFlow t q) j) ^ 2) := by
  apply monotone_of_deriv_nonneg
  · intro t
    exact (adaptiveFlow_square_deriv k q hq j t).differentiableAt
  · intro t
    rw [(adaptiveFlow_square_deriv k q hq j t).deriv]
    have hg := projectiveRate_mono (adaptiveFlow t q) hj
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hg)) (sq_nonneg _)

theorem adaptiveFlow_square_anti (k : Fin 4) (q : ProjectiveTrine)
    (hq : q ∈ affineOpen k) (j : Fin 3) (hj : k ≤ k.succAbove j) :
    Antitone (fun t : ℝ ↦ (affineChart k (adaptiveFlow t q) j) ^ 2) := by
  apply antitone_of_deriv_nonpos
  · intro t
    exact (adaptiveFlow_square_deriv k q hq j t).differentiableAt
  · intro t
    rw [(adaptiveFlow_square_deriv k q hq j t).deriv]
    have hg := projectiveRate_mono (adaptiveFlow t q) hj
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 hg)) (sq_nonneg _)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
