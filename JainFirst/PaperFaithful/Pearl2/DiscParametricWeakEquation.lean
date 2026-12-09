module

public import JainFirst.DiscSobolevComposition
import all JainFirst.DiscSobolevComposition
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Compact

/-! Vary the actual first-order compact-disc equation in the
same weak graph norm used by the marked trine boundary chart. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3000000

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

local notation "K" => closedBall (0 : ℂ) 1
local notation "W" => DiscW1p E p
local notation "J" => (ℂ →L[ℝ] E)

private def parameterValue (hp : 2 < p) (x : T × W) : C(K, T × E) :=
  ContinuousLinearMap.const ℝ K (ContinuousLinearMap.inl ℝ T E x.1) +
    ContinuousLinearMap.compLeftContinuous ℝ K (ContinuousLinearMap.inr ℝ T E) (representativeL hp x.2)

private theorem parameterValue_at (hp : 2 < p) (x : T × W) (z : K) :
    parameterValue hp x z = (x.1, representativeL hp x.2 z) := by
  simp [parameterValue, ContinuousLinearMap.compLeftContinuous_apply, AddMonoidHom.compLeftContinuous_apply]

private theorem parameterValue_diff (hp : 2 < p) : ContDiff ℝ 1 (parameterValue (T := T) (E := E) hp) :=
  (((ContinuousLinearMap.const ℝ K : T × E →L[ℝ] C(K, T × E)).contDiff).comp
    ((ContinuousLinearMap.inl ℝ T E).contDiff.comp contDiff_fst)).add
    ((ContinuousLinearMap.compLeftContinuous ℝ K (ContinuousLinearMap.inr ℝ T E)).contDiff.comp
      ((representativeL (E := E) hp).contDiff.comp contDiff_snd))

private def parameterCoefficient {G : Type} [TopologicalSpace G] (hp : 2 < p)
    (A : T × E → G) (hA : Continuous A) (x : T × W) : C(K, G) :=
  (⟨A, hA⟩ : C(T × E, G)).comp (parameterValue hp x)

private theorem contDiff_parameterCoefficient {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hp : 2 < p) {A : T × E → G} (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (parameterCoefficient hp A hA.continuous) :=
  (ContinuousMap.contDiff_postcomp 1 ⟨A, hA.continuous⟩ hA).comp (parameterValue_diff hp)

private theorem contDiff_applyDiscField {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (e : ℝ≥0∞) [Fact (1 ≤ e)] :
    ContDiff ℝ 1 (applyFieldL e : C(K, V →L[ℝ] G) → DiscLp V e →L[ℝ] DiscLp G e) :=
  ContinuousLinearMap.contDiff _

/-- An actual smooth principal-coefficient variation evaluated on
the closed-disc representative acts on the weak derivative. -/
def parametricDiscDbar (hp : 2 < p) (A : T × E → J →L[ℝ] E) (hA : Continuous A)
    (x : T × W) : DiscLp E p :=
  dbarL x.2 + applyFieldL p (parameterCoefficient hp A hA x) (derivativeL x.2)

theorem parametricDiscDbar_contDiff (hp : 2 < p) (A : T × E → J →L[ℝ] E)
    (hA : ContDiff ℝ 1 A) : ContDiff ℝ 1 (parametricDiscDbar hp A hA.continuous) := by
  have hC := contDiff_parameterCoefficient hp hA
  have hM := contDiff_applyDiscField (V := J) (G := E) (p : ℝ≥0∞)
  have hs : ContDiff ℝ 1 (Prod.snd : T × W → W) := contDiff_snd
  exact ((dbarL (E := E) (p := (p : ℝ≥0∞))).contDiff.comp hs).add
    ((hM.comp hC).clm_apply ((derivativeL (E := E) (p := (p : ℝ≥0∞))).contDiff.comp hs))

theorem parametricDiscDbar_ae (hp : 2 < p) (A : T × E → J →L[ℝ] E) (hA : Continuous A)
    (x : T × W) : parametricDiscDbar hp A hA x =ᵐ[discMeasure]
      fun z ↦ conjWirtingerPartL (derivativeL x.2 z) + A (x.1, valueL x.2 z) (derivativeL x.2 z) := by
  filter_upwards [Lp.coeFn_add (dbarL x.2) (applyFieldL p (parameterCoefficient hp A hA x) (derivativeL x.2)),
    (conjWirtingerPartL (E := E)).coeFn_compLpL (derivativeL x.2),
    applyFieldL_ae p (parameterCoefficient hp A hA x) (derivativeL x.2),
    representativeL_ae hp x.2, ae_restrict_mem disc.isOpen.measurableSet] with z hz hd he hrep hm
  change (dbarL x.2 + applyFieldL p (parameterCoefficient hp A hA x) (derivativeL x.2)) z = _
  rw [hz, Pi.add_apply, (show dbarL x.2 z = _ from hd), he, extendField,
    dite_eq_left (ball_subset_closedBall hm)]
  change _ + A (parameterValue hp x ⟨z, ball_subset_closedBall hm⟩) (derivativeL x.2 z) = _
  rw [parameterValue_at, hrep hm]

/-- The fixed central equation recovers the original weak operator on
the whole domain of the boundary chart. -/
theorem parametricDiscDbar_zero (hp : 2 < p) (A : T × E → J →L[ℝ] E) (hA : Continuous A)
    (h₀ : ∀ x, A (0, x) = 0) (u : W) : parametricDiscDbar hp A hA (0, u) = dbarL u := by
  have he : parameterCoefficient hp A hA (0, u) = 0 := by
    apply ContinuousMap.ext
    intro z
    change A (parameterValue hp (0, u) z) = 0
    rw [parameterValue_at, h₀]
  rw [parametricDiscDbar, he, map_zero, zero_apply, add_zero]

end JainFirst.DiscSobolev
