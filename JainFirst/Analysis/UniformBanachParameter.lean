module

public import JainFirst.Analysis.CompactRangeSuperposition
import all TauCeti.Analysis.Calculus.ContDiff.UniformOn
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Uniform state-ball control from joint Banach smoothness at the true
background and zero state. No compactness of the state ball is needed. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.Analysis

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Joint smoothness implies a modulus in the parameter for both the actual
map and its partial state derivative, uniform on one fixed state ball. -/
theorem exists_uniform_state_parameter_ball
    {F : P × X → Y} {U : Set (P × X)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) (p₀ : P) (h₀ : (p₀, 0) ∈ U) :
    ∃ r > (0 : ℝ), ball p₀ r ×ˢ ball (0 : X) r ⊆ U ∧
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ p ∈ ball p₀ r, ∀ q ∈ ball p₀ r,
        dist p q < η → ∀ x ∈ ball (0 : X) r,
          dist (F (p,x)) (F (q,x)) < ε ∧
          dist (fderiv ℝ (fun y : X ↦ F (p,y)) x)
            (fderiv ℝ (fun y : X ↦ F (q,y)) x) < ε := by
  let c : P × X := (p₀, 0)
  obtain ⟨r, hr, hsub, huc⟩ :=
    exists_uniformContDiffOn_thickening_of_isCompact
      (K := {c}) isCompact_singleton hU (singleton_subset_iff.mpr h₀) hF 1
  rw [thickening_singleton] at hsub huc
  have h :=
    (uniformContDiffOn_succ_iff_fderiv_of_isOpen
      (𝕜 := ℝ) (G := F) (n := 0) (isOpen_ball (x := c) (ε := r))).1 huc
  let L : ((P × X) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ X (P × X) Y).flip (ContinuousLinearMap.inr ℝ P X)
  have hD : UniformContinuousOn (fun z ↦ L (fderiv ℝ F z)) (ball c r) :=
    L.uniformContinuous.comp_uniformContinuousOn (uniformContDiffOn_zero_iff.1 h.2.2.2)
  have hmem {p : P} (hp : p ∈ ball p₀ r) {x : X} (hx : x ∈ ball 0 r) :
      (p,x) ∈ ball c r := by
    exact mem_ball.2 (max_lt (mem_ball.1 hp) (mem_ball.1 hx))
  have hstate {p : P} {x : X} (hz : (p,x) ∈ ball c r) :
      fderiv ℝ (fun y : X ↦ F (p,y)) x = L (fderiv ℝ F (p,x)) := by
    have hdiff := (hF.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp)
    exact (hdiff.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p x)).fderiv
  refine ⟨r, hr, fun ⟨p,x⟩ hz ↦ hsub (hmem hz.1 hz.2), ?_⟩
  intro ε hε
  obtain ⟨η₁,hη₁,hf⟩ := Metric.uniformContinuousOn_iff.1 h.2.1 ε hε
  obtain ⟨η₂,hη₂,hd⟩ := Metric.uniformContinuousOn_iff.1 hD ε hε
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
  intro p hp q hq hpq x hx
  have h₁ := hmem hp hx
  have h₂ := hmem hq hx
  have hdist : dist (p,x) (q,x) < min η₁ η₂ := by simpa only [dist_prod_same_right] using hpq
  rw [hstate h₁, hstate h₂]
  exact ⟨hf (p,x) h₁ (q,x) h₂ (hdist.trans_le (min_le_left _ _)),
    hd (p,x) h₁ (q,x) h₂ (hdist.trans_le (min_le_right _ _))⟩

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.exists_uniform_state_parameter_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_uniform_state_parameter_ball
