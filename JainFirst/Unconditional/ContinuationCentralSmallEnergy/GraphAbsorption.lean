module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphAlgebra

/-! Quantitative absorption for the pulled-back lower-triangular
structure. This uses the genuine lower-left block, which includes the
velocity of the moving gauge. -/

@[expose] public noncomputable section

open TauCeti

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The graph horizontal area dominates the mixed term on the confined
region, without needing a fibre-compatible horizontal lift. -/
theorem triangular_graph_pairing_positive
    (J : (ℝ × ℝ) × V →ₗ[ℝ] (ℝ × ℝ) × V) (B : LinearMap.BilinForm ℝ V)
    (horiz : ∀ p, (J p).1 = (-p.1.2, p.1.1))
    {μ b C : ℝ} (hμ : 0 < μ) (hC : b ^ 2 / (2 * μ) + 1 ≤ C)
    (hVert : ∀ v, μ * ‖v‖ ^ 2 ≤ B v (J (0,v)).2)
    (hMix : ∀ (a : ℝ × ℝ) v, -(b * ‖a‖ * ‖v‖) ≤ B v (J (a,0)).2)
    (p : (ℝ × ℝ) × V) :
    ‖p.1‖ ^ 2 + (μ / 2) * ‖p.2‖ ^ 2 ≤
      C * (p.1.1 * (J p).1.2 - p.1.2 * (J p).1.1) + B p.2 (J p).2 := by
  have hs : p = (p.1, 0) + (0,p.2) := by ext <;> simp
  have hlin : (J p).2 = (J (p.1,0)).2 + (J (0,p.2)).2 :=
    congrArg Prod.snd (show J p = J (p.1,0) + J (0,p.2) by
      calc
        J p = J ((p.1,0) + (0,p.2)) := congrArg J hs
        _ = _ := map_add J _ _)
  rw [horiz, hlin, map_add]
  have hbase : ‖p.1‖ ^ 2 ≤ p.1.1 * p.1.1 - p.1.2 * -p.1.2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total |p.1.1| |p.1.2| with h | h
    · rw [max_eq_right h, sq_abs]
      nlinarith [sq_nonneg p.1.1]
    · rw [max_eq_left h, sq_abs]
      nlinarith [sq_nonneg p.1.2]
  let A := ‖p.1‖
  let N := ‖p.2‖
  have hY : b * A * N ≤ (μ / 2) * N ^ 2 + b ^ 2 / (2 * μ) * A ^ 2 := by
    have hnon := div_nonneg (sq_nonneg (μ * N - b * A)) (by positivity : 0 ≤ 2 * μ)
    have he : (μ * N - b * A) ^ 2 / (2 * μ) =
        (μ / 2) * N ^ 2 - b * A * N + b ^ 2 / (2 * μ) * A ^ 2 := by
      field_simp
      ring
    rw [he] at hnon
    linarith
  have hC0 : 0 ≤ C := (by positivity : 0 ≤ b ^ 2 / (2 * μ) + 1).trans hC
  have h0 := mul_le_mul_of_nonneg_left hbase hC0
  have h1 := hVert p.2
  have h2 := hMix p.1 p.2
  have h3 := mul_le_mul_of_nonneg_right hC (sq_nonneg A)
  change A ^ 2 + μ / 2 * N ^ 2 ≤ _
  linarith

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.triangular_graph_pairing_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.triangular_graph_pairing_positive
