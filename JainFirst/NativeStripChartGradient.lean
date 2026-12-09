module

public import JainFirst.EmbeddedStripChartBound
public import JainFirst.StripBubble2Higher
import all JainFirst.StripBubble2Higher
import all JainFirst.StripBubble2Native
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! # The actual closed-strip gradient in a compact target chart -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

/-- The gradient in the actual chart within a closed neck rectangle is
controlled by the original embedded gradient. The same estimate includes
cuts and both physical boundary edges. -/
theorem exists_nativeStrip_chart_gradientBound
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {K : Set M} (hK : IsCompact K) (hKψ : K ⊆ ψ.source) :
    ∃ C > 0, ∀ {input output : HamiltonianChord D L₀ L₁}
      (u : Strip D input output) {a b : ℝ}, a < b →
      let Q := Icc a b ×ˢ Icc (0 : ℝ) 1
      MapsTo (stripMap u.map) Q K →
      ∀ z ∈ Q, ‖fderivWithin ℝ (ψ ∘ stripMap u.map) Q z‖ ≤
        C * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip (Complex.equivRealProdCLM.symm z)‖ := by
  obtain ⟨B, hB, hbound⟩ := exists_norm_mvfderiv_chart_le_ambient he he' ψ hK hKψ
  let A := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)
  let C := B * max 1 ‖A‖
  have hC : 0 < C := mul_pos hB (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro input output u a b hab
  let Q := Icc a b ×ˢ Icc (0 : ℝ) 1
  let v := stripMap u.map
  let w := ψ ∘ v
  change MapsTo v Q K → ∀ z ∈ Q, ‖fderivWithin ℝ w Q z‖ ≤
    C * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip (Complex.equivRealProdCLM.symm z)‖
  intro hmap z hz
  have hzS : z ∈ closedStrip := hz.2
  let p := Complex.equivRealProdCLM.symm z
  have hp : p ∈ complexStrip := hz.2
  have hQ := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one
  let d := mfderivWithin IR I v closedStrip z
  have hv := u.smooth.mdifferentiableOn (by simp) z hzS
  have hψ := ψ.mdifferentiableAt (by simp) (hKψ (hmap hz))
  have hw (q : ℝ × ℝ) : fderivWithin ℝ w Q z q = mvfderiv I ψ (v z) (d q) := by
    have h := (hψ.hasMFDerivAt.comp_hasMFDerivWithinAt z
      (hv.hasMFDerivWithinAt.mono (show Q ⊆ closedStrip from fun _ h ↦ h.2))
        ).mfderivWithin (hQ.uniqueMDiffOn z hz)
    rw [mfderivWithin_eq_fderivWithin] at h
    have hq := DFunLike.congr_fun h (show TangentSpace IR z from q)
    exact hq.trans (mvfderiv_apply_eq_mfderiv_apply (ψ : M → V) (v z) (d q)).symm
  have hvComplex : MapsTo Complex.equivRealProdCLM complexStrip closedStrip := fun _ h ↦ h
  have hEq : Complex.equivRealProdCLM p = z := Complex.equivRealProdCLM.apply_symm_apply z
  have hv' : MDifferentiableWithinAt IR I v closedStrip (Complex.equivRealProdCLM p) := by
    rwa [hEq]
  have hp' : HasMFDerivWithinAt Iℂ IR Complex.equivRealProdCLM complexStrip p
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ) :=
    (hasMFDerivAt_iff_hasFDerivAt.mpr Complex.equivRealProdCLM.hasFDerivAt).hasMFDerivWithinAt
  have huniq := (uniqueDiffOn_strip p hp).uniqueMDiffWithinAt
  have hD := mfderivWithin_comp p hv' hp'.mdifferentiableWithinAt hvComplex huniq
  rw [hp'.mfderivWithin huniq] at hD
  have hComplex (q : ℝ × ℝ) :
      fderivWithin ℝ (e ∘ u.complexMap) complexStrip p (A q) =
        mvfderiv I e (v z) (d q) := by
    have he'₀ : MDifferentiableAt I 𝓘(ℝ, W) e (u.complexMap p) := by
      change MDifferentiableAt I 𝓘(ℝ, W) e (v (Complex.equivRealProdCLM p))
      rw [hEq]
      exact he'.contMDiff.mdifferentiable (by simp) (v z)
    have h := (he'₀.hasMFDerivAt.comp_hasMFDerivWithinAt p
      ((u.complexMap_smooth.mdifferentiableOn (by simp) p hp).hasMFDerivWithinAt)
      ).mfderivWithin (uniqueDiffOn_strip p hp).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at h
    have hq := DFunLike.congr_fun h (show TangentSpace Iℂ p from A q)
    have hDq := DFunLike.congr_fun hD (show TangentSpace Iℂ p from A q)
    change mfderivWithin Iℂ I (v ∘ Complex.equivRealProdCLM) complexStrip p (A q) =
      mfderivWithin IR I v closedStrip (Complex.equivRealProdCLM p)
        (Complex.equivRealProdCLM (A q)) at hDq
    rw [hEq, show Complex.equivRealProdCLM (A q) = q from
      Complex.equivRealProdCLM.apply_symm_apply q] at hDq
    change fderivWithin ℝ (e ∘ u.complexMap) complexStrip p (A q) =
      mfderiv I 𝓘(ℝ, W) e (v (Complex.equivRealProdCLM p))
        (mfderivWithin Iℂ I (v ∘ Complex.equivRealProdCLM) complexStrip p (A q)) at hq
    rw [hDq, hEq] at hq
    exact hq.trans (mvfderiv_apply_eq_mfderiv_apply _ _ _).symm
  change ‖fderivWithin ℝ w Q z‖ ≤ C * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip p‖
  refine ContinuousLinearMap.opNorm_le_bound (fderivWithin ℝ w Q z) (by positivity) ?_
  intro q
  rw [hw]
  let L := fderivWithin ℝ (e ∘ u.complexMap) complexStrip p
  calc
    ‖mvfderiv I ψ (v z) (d q)‖ ≤ B * ‖L (A q)‖ := by
      rw [hComplex]
      exact hbound (v z) (hmap hz) _
    _ ≤ B * (‖L‖ * ‖A q‖) := mul_le_mul_of_nonneg_left (L.le_opNorm _) hB.le
    _ ≤ B * (‖L‖ * (max 1 ‖A‖ * ‖q‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (A.le_of_opNorm_le (le_max_right _ _) q) (norm_nonneg _)) hB.le
    _ = C * ‖L‖ * ‖q‖ := by dsimp [C]; ring

end JainFirst.Floer
