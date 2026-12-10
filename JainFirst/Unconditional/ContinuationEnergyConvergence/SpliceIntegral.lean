module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Window
public import JainFirst.Floer.StripOrbitEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration across the original moving splice

The two retained components exhaust the original infinite strip after their
literal source translations.  The width-two transition has measure two.
Consequently a uniform density bound tending to zero on that transition gives
convergence to the sum of the two component integrals.  Integrability of the
splice is proved from these hypotheses, rather than imposed as a separate
energy certificate.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- Restriction to a left half strip, with a strict boundary chosen so the
two exteriors and the closed transition form an exact partition. -/
def leftTruncation (f : Point → ℝ) (b : ℝ) : Point → ℝ :=
  {z : Point | z.1 < b}.indicator f

/-- Restriction to the corresponding right half strip. -/
def rightTruncation (f : Point → ℝ) (b : ℝ) : Point → ℝ :=
  {z : Point | b < z.1}.indicator f

private theorem integrable_leftTruncation {f : Point → ℝ}
    (hf : Integrable f ν) (b : ℝ) : Integrable (leftTruncation f b) ν :=
  hf.indicator (isOpen_lt continuous_fst continuous_const).measurableSet

private theorem integrable_rightTruncation {f : Point → ℝ}
    (hf : Integrable f ν) (b : ℝ) : Integrable (rightTruncation f b) ν :=
  hf.indicator (isOpen_lt continuous_const continuous_fst).measurableSet

/-- An integrable original density is exhausted by left half strips. -/
theorem integral_leftTruncation_tendsto
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {f : Point → ℝ} (hf : Integrable f ν) {b : ι → ℝ}
    (hb : Tendsto b p atTop) :
    Tendsto (fun n ↦ ∫ z, leftTruncation f (b n) z ∂ν) p (𝓝 (∫ z, f z ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
    (Eventually.of_forall fun n ↦ (integrable_leftTruncation hf (b n)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ _)
    hf.norm
  exact Eventually.of_forall fun z ↦ tendsto_const_nhds.congr'
    ((hb.eventually (eventually_gt_atTop z.1)).mono fun n hn ↦
      (indicator_of_mem (s := {y : Point | y.1 < b n}) (a := z) hn f).symm)

/-- An integrable original density is exhausted by right half strips. -/
theorem integral_rightTruncation_tendsto
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {f : Point → ℝ} (hf : Integrable f ν) {b : ι → ℝ}
    (hb : Tendsto b p atBot) :
    Tendsto (fun n ↦ ∫ z, rightTruncation f (b n) z ∂ν) p (𝓝 (∫ z, f z ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
    (Eventually.of_forall fun n ↦ (integrable_rightTruncation hf (b n)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ _)
    hf.norm
  exact Eventually.of_forall fun z ↦ tendsto_const_nhds.congr'
    ((hb.eventually (eventually_lt_atBot z.1)).mono fun n hn ↦
      (indicator_of_mem (s := {y : Point | b n < y.1}) (a := z) hn f).symm)

private theorem integrable_spliceWindow {f : Point → ℝ}
    (hf : AEStronglyMeasurable f ν) (c B : ℝ)
    (hB : ∀ z ∈ residualWindow c, ‖f z‖ ≤ B) :
    Integrable ((residualWindow c).indicator f) ν := by
  have : IsFiniteMeasure (Measure.restrict ν (residualWindow c)) :=
    ⟨by rw [Measure.restrict_apply_univ, measure_residualWindow]; norm_num⟩
  apply (integrable_indicator_iff (measurableSet_residualWindow c)).2
  apply (integrable_const B).mono' hf.restrict
  exact ae_restrict_of_forall_mem (measurableSet_residualWindow c) hB

private theorem splice_partition
    {f left right : Point → ℝ} {a b c : ℝ}
    (hL : ∀ z ∈ openStrip, z.1 < c - 1 → f z = left (z + (a, 0)))
    (hR : ∀ z ∈ openStrip, c + 1 < z.1 → f z = right (z + (b, 0)))
    (z : Point) (hz : z ∈ openStrip) :
    f z = leftTruncation left (c - 1 + a) (z + (a, 0)) +
      rightTruncation right (c + 1 + b) (z + (b, 0)) +
      (residualWindow c).indicator f z := by
  have hleft : z + (a, 0) ∈ {y : Point | y.1 < c - 1 + a} ↔ z.1 < c - 1 := by
    simp only [mem_ofPred_eq, Prod.fst_add, add_lt_add_iff_right]
  have hright : z + (b, 0) ∈ {y : Point | c + 1 + b < y.1} ↔ c + 1 < z.1 := by
    simp only [mem_ofPred_eq, Prod.fst_add, add_lt_add_iff_right]
  by_cases hLz : z.1 < c - 1
  · have hRz : ¬c + 1 < z.1 := by linarith
    have hW : z ∉ residualWindow c := by
      intro hzW
      have hh := (mem_residualWindow_iff.mp hzW).1
      have := (abs_le.mp hh).1
      linarith
    rw [leftTruncation, rightTruncation, indicator_of_mem (hleft.mpr hLz) left,
      indicator_of_notMem (mt hright.mp hRz) right, indicator_of_notMem hW f,
      add_zero, add_zero]
    exact hL z hz hLz
  · by_cases hRz : c + 1 < z.1
    · have hW : z ∉ residualWindow c := by
        intro hzW
        have hh := (mem_residualWindow_iff.mp hzW).1
        have := (abs_le.mp hh).2
        linarith
      rw [leftTruncation, rightTruncation, indicator_of_notMem (mt hleft.mp hLz) left,
        indicator_of_mem (hright.mpr hRz) right, indicator_of_notMem hW f,
        zero_add, add_zero]
      exact hR z hz hRz
    · have hW : z ∈ residualWindow c :=
        mem_residualWindow_iff.mpr ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hz⟩
      rw [leftTruncation, rightTruncation, indicator_of_notMem (mt hleft.mp hLz) left,
        indicator_of_notMem (mt hright.mp hRz) right, indicator_of_mem hW f,
        zero_add, zero_add]

/-- Exact exterior agreement and a bounded width-two transition imply
integrability on the infinite original strip. -/
theorem integrable_of_moving_splice
    {f left right : Point → ℝ} (hf : AEStronglyMeasurable f ν)
    (hl : Integrable left ν) (hr : Integrable right ν) (a b c B : ℝ)
    (hL : ∀ z ∈ openStrip, z.1 < c - 1 → f z = left (z + (a, 0)))
    (hR : ∀ z ∈ openStrip, c + 1 < z.1 → f z = right (z + (b, 0)))
    (hB : ∀ z ∈ residualWindow c, ‖f z‖ ≤ B) : Integrable f ν := by
  have hli := (measurePreserving_stripTranslate a).integrable_comp_of_integrable
    (integrable_leftTruncation hl (c - 1 + a))
  have hri := (measurePreserving_stripTranslate b).integrable_comp_of_integrable
    (integrable_rightTruncation hr (c + 1 + b))
  apply ((hli.add hri).add (integrable_spliceWindow hf c B hB)).congr
  filter_upwards [openStrip_ae] with z hz
  exact (splice_partition hL hR z hz).symm

/-- The literal translated exteriors converge to both full component
integrals.  A vanishing density bound on the actual width-two splice removes
the only remaining integral. -/
theorem integral_tendsto_of_moving_splice
    {ι : Type*} {p : Filter ι} [p.IsCountablyGenerated]
    {f : ι → Point → ℝ} {left right : Point → ℝ}
    (hl : Integrable left ν) (hr : Integrable right ν)
    (a b c ε : ι → ℝ)
    (hleft : Tendsto (fun n ↦ c n - 1 + a n) p atTop)
    (hright : Tendsto (fun n ↦ c n + 1 + b n) p atBot)
    (hε : Tendsto ε p (𝓝 0))
    (hf : ∀ᶠ n in p, AEStronglyMeasurable (f n) ν)
    (hL : ∀ᶠ n in p, ∀ z ∈ openStrip, z.1 < c n - 1 →
      f n z = left (z + (a n, 0)))
    (hR : ∀ᶠ n in p, ∀ z ∈ openStrip, c n + 1 < z.1 →
      f n z = right (z + (b n, 0)))
    (hB : ∀ᶠ n in p, ∀ z ∈ residualWindow (c n), ‖f n z‖ ≤ ε n) :
    Tendsto (fun n ↦ ∫ z, f n z ∂ν) p
      (𝓝 ((∫ z, left z ∂ν) + ∫ z, right z ∂ν)) := by
  have hmid : Tendsto (fun n ↦ ∫ z in residualWindow (c n), f n z ∂ν) p (𝓝 0) := by
    apply squeeze_zero_norm' (hB.mono fun n hn ↦ ?_)
      (by simpa only [zero_mul] using hε.mul_const 2)
    have hmeasure : ν (residualWindow (c n)) < ⊤ := by
      rw [measure_residualWindow]; norm_num
    simpa only [measureReal_def, measure_residualWindow, ENNReal.toReal_ofNat] using
      norm_setIntegral_le_of_norm_le_const hmeasure hn
  have hsum := ((integral_leftTruncation_tendsto hl hleft).add
    (integral_rightTruncation_tendsto hr hright)).add hmid
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [hf, hL, hR, hB] with n hfn hLn hRn hBn
  have hli := (measurePreserving_stripTranslate (a n)).integrable_comp_of_integrable
    (integrable_leftTruncation hl (c n - 1 + a n))
  have hri := (measurePreserving_stripTranslate (b n)).integrable_comp_of_integrable
    (integrable_rightTruncation hr (c n + 1 + b n))
  have hmi := integrable_spliceWindow hfn (c n) (ε n) hBn
  symm
  calc
    (∫ z, f n z ∂ν) = ∫ z, leftTruncation left (c n - 1 + a n) (z + (a n, 0)) +
        rightTruncation right (c n + 1 + b n) (z + (b n, 0)) +
        (residualWindow (c n)).indicator (f n) z ∂ν := by
      apply integral_congr_ae
      filter_upwards [openStrip_ae] with z hz
      exact splice_partition hLn hRn z hz
    _ = _ := by
      rw [integral_add
          (f := fun z : Point ↦ leftTruncation left (c n - 1 + a n) (z + (a n, 0)) +
            rightTruncation right (c n + 1 + b n) (z + (b n, 0)))
          (g := (residualWindow (c n)).indicator (f n)) (hli.add hri) hmi,
        integral_add
          (f := fun z : Point ↦ leftTruncation left (c n - 1 + a n) (z + (a n, 0)))
          (g := fun z : Point ↦ rightTruncation right (c n + 1 + b n) (z + (b n, 0)))
          hli hri,
        (measurePreserving_stripTranslate (a n)).integral_comp
          (Homeomorph.addRight (a n, 0)).measurableEmbedding
          (leftTruncation left (c n - 1 + a n)),
        (measurePreserving_stripTranslate (b n)).integral_comp
          (Homeomorph.addRight (b n, 0)).measurableEmbedding
          (rightTruncation right (c n + 1 + b n)),
        integral_indicator (measurableSet_residualWindow (c n))]

end JainFirst.Unconditional.ContinuationEnergyConvergence
