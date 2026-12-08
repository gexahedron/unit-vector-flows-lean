module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformMetric
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceTargetMetric
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! A two-sided comparison of W's own ordinary target frame with the
literal datum metric, uniform before the face, node, and scale. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "Ω" => sphereProductForm D

/-- The exact measured W's target frame and original datum metric have
one positive two-sided constant. Neither the chart nor the parameter
dependent conformal measure is replaced. The estimate holds on the
whole physical strip, hence on the residual support in particular. -/
theorem RetainedJointOriginalDiscW.exists_ordinary_measuredFrame_tame_comparison
    (W : RetainedJointOriginalDiscW P δ) :
    ∃ C > (0 : ℝ), ∀ (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
      (node ε : ℝ) (hε : 0 < ε),
      let Q := W.ordinaryMeasured s c node ε hε
      ∀ b ∈ Q.region, ∀ z ∈ Floer.closedStrip,
        ∀ v : TangentSpace Iₛ (stripMap (Q.map b) z),
          let x := stripMap (Q.map b) z
          let n := Real.sqrt ((Ω).eval₂ x v ((P.data s).complexStructure.tangentEndomorphism (z.2,x) v))
          ‖Q.frame b z v‖ ≤ C * n ∧ n ≤ C * ‖Q.frame b z v‖ := by
  classical
  have hFor (s : Finset E) := exists_sphere_product_model_norm_le_original_tame D (P.data s)
  have hRev (s : Finset E) := exists_original_tame_norm_le_sphere_product_model D (P.data s)
  choose F₀ hF₀ hFor' using hFor
  choose R₀ hR₀ hRev' using hRev
  let B (s : Finset E) := (W.ordinary s).frameBound
  have hB (s : Finset E) : 0 < B s := (W.ordinary s).frameBound_pos
  let S := ∑ s : Finset E, B s * (F₀ s + R₀ s)
  have hS : 0 ≤ S := by
    change 0 ≤ ∑ s : Finset E, B s * (F₀ s + R₀ s)
    exact Finset.sum_nonneg (fun s _ ↦ mul_nonneg (hB s).le (by linarith [hF₀ s,hR₀ s]))
  let C := 1 + S
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,fun s c node ε hε ↦ ?_⟩
  let Q := W.ordinaryMeasured s c node ε hε
  dsimp only
  intro b hb z hz v
  let x := stripMap (Q.map b) z
  let n := Real.sqrt ((Ω).eval₂ x v ((P.data s).complexStructure.tangentEndomorphism (z.2,x) v))
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hm : (tangentSpaceCastModel Iₛ x v : Fibre) = (show Fibre from v) := rfl
  have hF : ‖tangentSpaceCastModel Iₛ x v‖ ≤ F₀ s * n := by
    rw [hm]
    exact hFor' s z.2 hz x v
  have hR : n ≤ R₀ s * ‖tangentSpaceCastModel Iₛ x v‖ := hRev' s z.2 hz x v
  have hStage : B s * (F₀ s + R₀ s) ≤ S := by
    change B s * (F₀ s + R₀ s) ≤ ∑ j : Finset E, B j * (F₀ j + R₀ j)
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hB j).le (add_nonneg (hF₀ j).le (hR₀ j).le)) (Finset.mem_univ s)
  have hBCF : B s * F₀ s ≤ C := by
    have hh := mul_le_mul_of_nonneg_left (show F₀ s ≤ F₀ s + R₀ s by linarith [hR₀ s]) (hB s).le
    exact (hh.trans hStage).trans (by dsimp [C]; linarith)
  have hBCR : R₀ s * B s ≤ C := by
    rw [mul_comm]
    have hh := mul_le_mul_of_nonneg_left (show R₀ s ≤ F₀ s + R₀ s by linarith [hF₀ s]) (hB s).le
    exact (hh.trans hStage).trans (by dsimp [C]; linarith)
  let Q₀ := ((W.ordinary s).rows c node ε hε).val
  have hb₀ : Q.sourceEquiv.symm b ∈ Q₀.chart.region := hb
  obtain ⟨hFr,hIn⟩ := ((W.ordinary s).rows c node ε hε).property.2.2.2
    (Q.sourceEquiv.symm b) hb₀ z hz v
  change ‖Q.frame b z v‖ ≤ B s * ‖tangentSpaceCastModel Iₛ x v‖ at hFr
  change ‖tangentSpaceCastModel Iₛ x v‖ ≤ B s * ‖Q.frame b z v‖ at hIn
  change ‖Q.frame b z v‖ ≤ C * n ∧ n ≤ C * ‖Q.frame b z v‖
  constructor
  · calc
      ‖Q.frame b z v‖ ≤ B s * ‖tangentSpaceCastModel Iₛ x v‖ := hFr
      _ ≤ B s * (F₀ s * n) := mul_le_mul_of_nonneg_left hF (hB s).le
      _ = (B s * F₀ s) * n := by rw [mul_assoc]
      _ ≤ C * n := mul_le_mul_of_nonneg_right hBCF hn
  · calc
      n ≤ R₀ s * ‖tangentSpaceCastModel Iₛ x v‖ := hR
      _ ≤ R₀ s * (B s * ‖Q.frame b z v‖) := mul_le_mul_of_nonneg_left hIn (hR₀ s).le
      _ = (R₀ s * B s) * ‖Q.frame b z v‖ := by rw [mul_assoc]
      _ ≤ C * ‖Q.frame b z v‖ := mul_le_mul_of_nonneg_right hBCR (norm_nonneg _)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_measuredFrame_tame_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_measuredFrame_tame_comparison

end JainFirst.Unconditional.DiscNonlinear
