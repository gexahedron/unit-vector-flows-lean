module

public import JainFirst.DiscSobolevComposition
public import JainFirst.PaperFaithful.Pearl2.DiscParametricWeakEquation
import all JainFirst.DiscSobolevComposition
import all JainFirst.PaperFaithful.Pearl2.DiscParametricWeakEquation
import all TauCeti.Analysis.Sobolev.GraphStep.Basic

/-!
# Smooth weak disc equations and changes in the target

Global smooth target superposition is smooth in the completed Sobolev graph.
The value and the weak derivative are controlled simultaneously by smooth
compact-source superposition and bounded multiplication. The fixed physical
Cauchy–Riemann section is therefore smooth when its target coefficient is
smooth. No differentiability of source reparametrization in a Sobolev norm
is used.
-/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1650000

local notation "K" => closedBall (0 : ℂ) 1

private theorem contDiff_closedSubmodule_infty {D F : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Submodule ℝ F} (hS : IsClosed (S : Set F)) {f : D → S}
    (hf : ContDiff ℝ ∞ (fun x ↦ (f x : F))) : ContDiff ℝ ∞ f := by
  have hq := hf.ftaylorSeries
  obtain ⟨q, hq'⟩ := S.subtypeₗᵢ.exists_hasFTaylorSeriesUpTo_of_comp hq
    (fun m hm x v ↦ by
      exact ⟨⟨_, hq.apply_mem_of_range_subset hS
        (by rintro _ ⟨x, rfl⟩; exact (f x).2) m hm x v⟩, rfl⟩)
  exact hq'.contDiff

section Graph

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

private theorem contDiff_graphRepresentative_infty (hp : 2 < p) :
    ContDiff ℝ ∞ (graphRepresentative (E := E) hp) :=
  contDiff_const.add ((ContinuousLinearMap.compLeftContinuous ℝ K
    (ContinuousLinearMap.inr ℝ ℂ E)).contDiff.comp
      (representativeL (E := E) (q := p) hp).contDiff)

private theorem contDiff_composeField_infty {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hp : 2 < p) {g : ℂ × E → G} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (composeField hp g hg.continuous) :=
  (ContinuousMap.contDiff_postcomp (⊤ : ℕ∞) ⟨g, hg.continuous⟩ hg).comp
    (contDiff_graphRepresentative_infty hp)

omit [FiniteDimensional ℝ F] in
/-- Smooth domain-dependent target superposition is smooth in the actual
first-order completed Sobolev graph norm. -/
theorem contDiff_discCompose_infty (hp : 2 < p) (g : ℂ × E → F) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (discCompose hp g (hg.of_le (by simp))) := by
  let hg₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hV : ContDiff ℝ ∞ (composeValue hp g hg₂) :=
    (fieldLpL (F := F) p).contDiff.comp (contDiff_composeField_infty hp hg)
  have hL₁ : ContDiff ℝ ∞
      (firstJetL (E := E) (F := F) : (ℂ × E →L[ℝ] F) → (ℂ →L[ℝ] F)) :=
    ContinuousLinearMap.contDiff _
  have hL₂ : ContDiff ℝ ∞
      (secondJetL (E := E) (F := F) :
        (ℂ × E →L[ℝ] F) → (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F)) :=
    ContinuousLinearMap.contDiff _
  have h₁ := contDiff_composeField_infty hp (hL₁.comp hD)
  have h₂ := contDiff_composeField_infty hp (hL₂.comp hD)
  have hBilin : ContDiff ℝ ∞
      (applyFieldL p : C(K, (ℂ →L[ℝ] E) →L[ℝ] (ℂ →L[ℝ] F)) →
        DiscLp (ℂ →L[ℝ] E) p →L[ℝ] DiscLp (ℂ →L[ℝ] F) p) :=
    ContinuousLinearMap.contDiff _
  have hDer : ContDiff ℝ ∞ (composeDerivative hp g hg₂) :=
    ((fieldLpL (F := ℂ →L[ℝ] F) p).contDiff.comp h₁).add
      ((hBilin.comp h₂).clm_apply
        (derivativeL (E := E) (p := (p : ℝ≥0∞))).contDiff)
  apply contDiff_closedSubmodule_infty
    (weakDerivStepSubmodule volume disc p (ContinuousLinearMap.id ℝ (DiscLp F p))).isClosed
  let J := WithLp.prodContinuousLinearEquiv 2 ℝ (DiscLp F p) (DiscLp (ℂ →L[ℝ] F) p)
  change ContDiff ℝ ∞ (fun u ↦ J.symm (composeValue hp g hg₂ u, composeDerivative hp g hg₂ u))
  exact J.symm.contDiff.comp (hV.prodMk hDer)

end Graph

section Section

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

local notation "W" => DiscW1p E p
local notation "J" => (ℂ →L[ℝ] E)

private theorem contDiff_parameterValue_infty (hp : 2 < p) :
    ContDiff ℝ ∞ (parameterValue (T := T) (E := E) hp) :=
  (((ContinuousLinearMap.const ℝ K : T × E →L[ℝ] C(K, T × E)).contDiff).comp
    ((ContinuousLinearMap.inl ℝ T E).contDiff.comp contDiff_fst)).add
    ((ContinuousLinearMap.compLeftContinuous ℝ K (ContinuousLinearMap.inr ℝ T E)).contDiff.comp
      ((representativeL (E := E) hp).contDiff.comp contDiff_snd))

/-- The actual weak Cauchy–Riemann section is smooth for any jointly smooth
physical coefficient, in the unaltered weak Sobolev graph and Lᵖ target. -/
theorem contDiff_parametricDiscDbar_infty (hp : 2 < p) (A : T × E → J →L[ℝ] E)
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (parametricDiscDbar hp A hA.continuous) := by
  have hQ : ContDiff ℝ ∞ (parameterCoefficient hp A hA.continuous) :=
    (ContinuousMap.contDiff_postcomp (⊤ : ℕ∞) ⟨A, hA.continuous⟩ hA).comp
      (contDiff_parameterValue_infty hp)
  have hM : ContDiff ℝ ∞
      (applyFieldL (p : ℝ≥0∞) : C(K, J →L[ℝ] E) → DiscLp J p →L[ℝ] DiscLp E p) :=
    ContinuousLinearMap.contDiff _
  have hs : ContDiff ℝ ∞ (Prod.snd : T × W → W) := contDiff_snd
  exact ((dbarL (E := E) (p := (p : ℝ≥0∞))).contDiff.comp hs).add
    ((hM.comp hQ).clm_apply ((derivativeL (E := E) (p := (p : ℝ≥0∞))).contDiff.comp hs))

end Section

end JainFirst.DiscSobolev
