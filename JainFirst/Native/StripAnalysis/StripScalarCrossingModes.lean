module

public import JainFirst.Native.StripAnalysis.StripRealBoundaryModes
public import JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
public import JainFirst.Native.StripAnalysis.StripScalarModeForcing
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Actual kernel and range elements of a native scalar crossing strip. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- With a gap to the other transverse modes, only the constant mode crosses. -/
theorem scalarStripCrossing_tailRates {a : ℝ} (ha : 0 < a) (hπ : 2 * a ≤ Real.pi) (k : ℤ) :
    a ≤ |scalarStripModeRate k - a| ∧ a ≤ |scalarStripModeRate k + a| := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h := mul_le_mul_of_nonneg_left hk' Real.pi_pos.le
    simp only [scalarStripModeRate]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · subst k
    simp [scalarStripModeRate, abs_of_pos ha]
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have h := mul_le_mul_of_nonneg_left hk' Real.pi_pos.le
    simp only [scalarStripModeRate]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    constructor <;> linarith

/-- Every smooth longitudinal forcing in any single real mode belongs to the
range of the actual weighted crossing operator. -/
theorem exists_scalarStripCrossing_mode_forcing {a δ : ℝ} (ha : 0 < a)
    (hπ : 2 * a ≤ Real.pi) (hδ : δ < a) (k : ℤ) (g : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgC : HasCompactSupport g)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ∃ x : StripW1p δ scalarStripRealPlanes p,
      scalarStripOperator (scalarStripCrossingPotential a ha.le) δ p x =ᵐ[ν]
        fun z ↦ Real.exp (δ * |z.1|) • scalarStripModeField k g z := by
  let freq := scalarStripModeRate k
  let b (s : ℝ) := freq + scalarStripCrossing a s
  have hb : ContDiff ℝ ∞ b := contDiff_const.add (contDiff_scalarStripCrossing a)
  obtain ⟨u, hu, hEq, C, R, hC, _, hTail⟩ := exists_scalarTrajectory_solution_of_ordered_tails b g
    hb hg hgC (left := freq - a) (right := freq + a) (rate := a) (R₀ := 1)
    (by linarith) (scalarStripCrossing_tailRates ha hπ k).1 (scalarStripCrossing_tailRates ha hπ k).2
    (fun s hs ↦ by dsimp only [b]; rw [scalarStripCrossing_left a hs, sub_eq_add_neg])
    (fun s hs ↦ by dsimp only [b]; rw [scalarStripCrossing_right a hs])
  obtain ⟨x, _, hRead⟩ := exists_scalarStripMode_of_exp_decay hδ hC k u hu hTail p hp
  refine ⟨x, ?_⟩
  filter_upwards [hRead (scalarStripCrossingPotential a ha.le)] with z hz
  rw [hz, scalarStripCrossingPotential_apply, show deriv u z.1 + (freq + scalarStripCrossing a z.1) *
    u z.1 = g z.1 from hEq z.1]
  rfl

/-- The positive real crossing has a concrete nonzero completed zero mode. -/
theorem exists_scalarStripCrossing_kernel_vector {a δ : ℝ} (ha : 0 < a) (hδ : δ < a) :
    ∃ x : StripW1p δ scalarStripRealPlanes 4,
      x ≠ 0 ∧ scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4 x = 0 ∧
      (x.val : Point → ℂ × ℂ × ℂ) =ᵐ[ν] stripJet δ (scalarStripModeField 0 (scalarStripCrossingProfile a)) := by
  let u := scalarStripCrossingProfile a
  let U := scalarStripModeField 0 u
  obtain ⟨C, hC, hTail⟩ := exists_scalarStripCrossingProfile_exp_decay ha
  obtain ⟨x, hx, hRead⟩ := exists_scalarStripMode_of_exp_decay hδ hC 0 u
    (contDiff_scalarStripCrossingProfile a) hTail 4 (by norm_num)
  refine ⟨x, ?_, ?_, hx⟩
  · intro hx0
    have hv0 : x.val = (0 : Lp (ℂ × ℂ × ℂ) 4 ν) :=
      congrArg Subtype.val hx0
    have hf : (fun z : Point ↦ Real.exp (δ * |z.1|) • U z) =ᵐ[ν] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hx, Lp.coeFn_zero (ℂ × ℂ × ℂ) 4 ν] with z hz h0
      have h := congrArg Prod.fst (hz.symm.trans (hv0 ▸ h0))
      exact h
    have hU := (contDiff_scalarStripModeField 0 (contDiff_scalarStripCrossingProfile a)).continuous
    have hφ : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|) • U z) :=
      ((continuous_const.mul (continuous_abs.comp continuous_fst)).rexp).smul hU
    have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
    have hh := Measure.eqOn_open_of_ae_eq hf hOpen hφ.continuousOn continuousOn_const
      (show ((0, 1 / 2) : Point) ∈ Floer.openStrip from by norm_num [Floer.openStrip])
    simp [U, u, scalarStripCrossingProfile_zero, scalarStripModeField, scalarStripMode,
      scalarStripModeRate] at hh
  · apply Lp.ext
    filter_upwards [hRead (scalarStripCrossingPotential a ha.le), Lp.coeFn_zero ℂ 4 ν] with z hz h0
    have hODE : deriv u z.1 + (scalarStripModeRate 0 +
        scalarStripCrossingPotential a ha.le z.1) * u z.1 = 0 := by
      rw [scalarStripCrossingPotential_apply, show deriv u z.1 = -scalarStripCrossing a z.1 * u z.1 from
        (hasDerivAt_scalarStripCrossingProfile a z.1).deriv]
      simp [scalarStripModeRate]
    rw [hz, hODE]
    simpa only [Complex.ofReal_zero, zero_mul, smul_zero, Pi.zero_apply] using h0.symm

end JainFirst.Native.StripAnalysis

