module

public import JainFirst.Pairwise.TrineAmbientNativeStrips
public import JainFirst.Native.StripAnalysis.DecayingMembership
import JainFirst.Pairwise.BalancedHamiltonian
import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Native.StripAnalysis.SmoothMembership
import all JainFirst.Floer.StripDomain

/-! The derivative of the actual trine arc as a vector in the weighted strip completion. -/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2 Native.StripAnalysis Simplification12

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem contDiff_arcSpeed (negative : Bool) (ε : ℝ) :
    ContDiff ℝ ∞ (arcSpeed negative ε) := by
  have h : ContDiff ℝ ∞ (fun s : ℝ ↦ ε / Real.cosh (ε * s)) :=
    contDiff_const.div (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))
      (fun s ↦ (Real.cosh_pos (ε * s)).ne')
  cases negative
  · exact h
  · exact h.neg

/-- The derivative of the actual longitudinal speed along either arc. -/
theorem hasDerivAt_arcSpeed (negative : Bool) (ε s : ℝ) :
    HasDerivAt (arcSpeed negative ε)
      (-(ε * Real.tanh (ε * s)) * arcSpeed negative ε s) s := by
  have hg := scalarGauge_hasDerivAt (ε := ε) (hasDerivAt_const s (0 : ℝ))
  have hp : HasDerivAt (arcSpeed false ε)
      (-(ε * Real.tanh (ε * s)) * arcSpeed false ε s) s := by
    change HasDerivAt (fun y : ℝ ↦ ε / Real.cosh (ε * y))
      (-(ε * Real.tanh (ε * s)) * (ε / Real.cosh (ε * s))) s
    simpa [scalarGauge, arcSpeed, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hg.const_mul ε
  cases negative
  · exact hp
  · change HasDerivAt (-(arcSpeed false ε))
      (-(ε * Real.tanh (ε * s)) * (-arcSpeed false ε s)) s
    simpa only [mul_neg] using hp.neg

theorem deriv_arcSpeed_add (negative : Bool) (ε s : ℝ) :
    deriv (arcSpeed negative ε) s + (ε * Real.tanh (ε * s)) * arcSpeed negative ε s = 0 := by
  rw [(hasDerivAt_arcSpeed negative ε s).deriv, neg_mul, neg_add_cancel]

private theorem norm_arcSpeed_le_exp {ε : ℝ} (hε : 0 < ε) (negative : Bool) (s : ℝ) :
    ‖arcSpeed negative ε s‖ ≤ (2 * ε) * Real.exp (-(ε * |s|)) := by
  have hcosh := (cosh_exp_abs_bounds (ε * s)).1
  rw [abs_mul, abs_of_nonneg hε.le] at hcosh
  have hp : ε / Real.cosh (ε * s) ≤ (2 * ε) * Real.exp (-(ε * |s|)) := by
    apply (div_le_iff₀ (Real.cosh_pos _)).2
    have hprod : ((2 * ε) * Real.exp (-(ε * |s|))) * (Real.exp (ε * |s|) / 2) = ε := by
      calc
        _ = ε * (Real.exp (-(ε * |s|)) * Real.exp (ε * |s|)) := by ring
        _ = ε := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact hprod.symm.trans_le (mul_le_mul_of_nonneg_left hcosh (by positivity))
  have hpos : 0 ≤ ε / Real.cosh (ε * s) := div_nonneg hε.le (Real.cosh_pos _).le
  cases negative
  · change ‖ε / Real.cosh (ε * s)‖ ≤ _
    rwa [Real.norm_of_nonneg hpos]
  · change ‖-(ε / Real.cosh (ε * s))‖ ≤ _
    rwa [norm_neg, Real.norm_of_nonneg hpos]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem arcTranslation_partials (negative : Bool) (ε : ℝ) (v : V)
    (z : Point) (hz : z ∈ Floer.closedStrip) :
    let ξ := fun w : Point ↦ arcSpeed negative ε w.1 • v
    fderivWithin ℝ ξ Floer.closedStrip z (1, 0) =
      -(ε * Real.tanh (ε * z.1)) • ξ z ∧
    fderivWithin ℝ ξ Floer.closedStrip z (0, 1) = 0 := by
  dsimp only
  have h := ((hasDerivAt_arcSpeed negative ε z.1).smul_const v).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  change HasFDerivAt (fun w : Point ↦ arcSpeed negative ε w.1 • v) _ z at h
  rw [h.hasFDerivWithinAt.fderivWithin (closedStrip_uniqueDiff z hz)]
  constructor
  · change (1 : ℝ) • ((-(ε * Real.tanh (ε * z.1)) * arcSpeed negative ε z.1) • v) = _
    rw [one_smul, mul_smul]
  · change (0 : ℝ) • ((-(ε * Real.tanh (ε * z.1)) * arcSpeed negative ε z.1) • v) = 0
    exact zero_smul _ _

/-- The actual weighted jet has the longitudinal speed and its derivative, with zero
transverse derivative. -/
theorem stripJet_arcTranslation (δ : ℝ) (negative : Bool) (ε : ℝ) (v : V)
    (z : Point) (hz : z ∈ Floer.closedStrip) :
    stripJet δ (fun w : Point ↦ arcSpeed negative ε w.1 • v) z =
      Real.exp (δ * |z.1|) • (arcSpeed negative ε z.1 • v,
        -(ε * Real.tanh (ε * z.1)) • (arcSpeed negative ε z.1 • v), 0) := by
  obtain ⟨hs, ht⟩ := arcTranslation_partials negative ε v z hz
  rw [stripJet, hs, ht]

private theorem norm_arcTranslation_jet_le_exp {ε : ℝ} (hε : 0 < ε) (negative : Bool) (v : V)
    (z : Point) (hz : z ∈ Floer.closedStrip) :
    let ξ := fun w : Point ↦ arcSpeed negative ε w.1 • v
    ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
        fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤
      ((1 + ε) * (2 * ε * ‖v‖)) * Real.exp (-(ε * |z.1|)) := by
  dsimp only
  obtain ⟨hs, ht⟩ := arcTranslation_partials negative ε v z hz
  rw [hs, ht, mul_assoc (1 + ε)]
  have hval : ‖arcSpeed negative ε z.1 • v‖ ≤
      (2 * ε * ‖v‖) * Real.exp (-(ε * |z.1|)) := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (norm_arcSpeed_le_exp hε negative z.1) (norm_nonneg v)).trans_eq
      (by ring)
  have hcoef : ‖-(ε * Real.tanh (ε * z.1))‖ ≤ ε := by
    rw [norm_neg, norm_mul, Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
    exact mul_le_of_le_one_right hε.le (Real.abs_tanh_lt_one _).le
  refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩
  · exact hval.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · rw [norm_smul]
    exact mul_le_mul (hcoef.trans (by linarith)) hval (norm_nonneg _) (by positivity)
  · rw [norm_zero]
    positivity

/-- The translation direction of either actual arc is a nonzero element of the literal
weighted strip completion for every weight below its decay rate. -/
theorem exists_arcTranslationVector [FiniteDimensional ℝ V] (negative : Bool) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (hδε : δ < ε) (P : Bool → ℝ → Submodule ℝ V)
    (v : V) (hv : v ≠ 0) (hP : ∀ side s, v ∈ P side s) :
    ∃ b : StripW1p δ P 4, b ≠ 0 ∧
      (b.val : Point → V × V × V) =ᵐ[μ] stripJet δ (fun w : Point ↦ arcSpeed negative ε w.1 • v) := by
  let ξ (z : Point) := arcSpeed negative ε z.1 • v
  have hξ : ContDiff ℝ ∞ ξ := ((contDiff_arcSpeed negative ε).comp contDiff_fst).smul contDiff_const
  have hplanes (s : ℝ) : ξ (s, 0) ∈ P false s ∧ ξ (s, 1) ∈ P true s :=
    ⟨(P false s).smul_mem _ (hP false s), (P true s).smul_mem _ (hP true s)⟩
  obtain ⟨b, hb⟩ := exists_stripW1p_of_exp_decay (C := (1 + ε) * (2 * ε * ‖v‖)) (R := 0)
    hδε P 4 (by norm_num) ξ hξ.contDiffOn hplanes
    (fun z hz _ ↦ norm_arcTranslation_jet_le_exp hε negative v z hz)
  refine ⟨b, ?_, hb⟩
  intro hzero
  let z : Point := (0, 1 / 2)
  have hz : z ∈ Floer.closedStrip := by
    change (1 / 2 : ℝ) ∈ Icc 0 1
    norm_num
  have hb₀ : b.val = 0 := congrArg Subtype.val hzero
  obtain ⟨C, _, hC⟩ := exists_growingStrip_value_bound (E := V) δ hδ
  have hvb := hC ξ b.val (hξ.contDiffOn.of_le (by simp)) hb z hz
  rw [hb₀, norm_zero, mul_zero] at hvb
  have hξz : ξ z = 0 := norm_eq_zero.mp (le_antisymm hvb (norm_nonneg _))
  have hs : arcSpeed negative ε z.1 ≠ 0 := by
    cases negative <;> simp [arcSpeed, z, hε.ne']
  exact hv ((smul_eq_zero.mp hξz).resolve_left hs)

end JainFirst.Pairwise.TrineAmbient
