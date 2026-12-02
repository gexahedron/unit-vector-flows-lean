module

public import JainFirst.Native.SliceStationaryStrips
public import JainFirst.StripEndConvergence
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip
import Mathlib.Topology.Order.Bornology

/-!
# Compactification of the native strip value reader

The specified horizontal parameter extends to a homeomorphism from the
extended real line. Continuous values vanishing at infinity therefore extend
to the native square with zero on both asymptotic sides.
-/

public noncomputable section

open Filter Function Metric Set
open scoped Topology ZeroAtInfty

namespace JainFirst.NativeInterface.V2

open Floer
open Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem parameter_compactification :
    ∃ v : C(EReal × Icc (0 : ℝ) 1, ChordInterval),
      (∀ s : ℝ, ∀ r, v (s, r) = stripParameter s) ∧
        (∀ r, v (⊥, r) = chordStart) ∧ (∀ r, v (⊤, r) = chordFinish) := by
  exact exists_continuous_stripCompactification
    (Native.Slice.Block.continuous_stripParameter.comp continuous_fst).continuousOn
    (stripParameter_tendsto_atBot.tendstoUniformlyOn_const _)
    (stripParameter_tendsto_atTop.tendstoUniformlyOn_const _)

private def extendedParameter : C(EReal, ChordInterval) :=
  parameter_compactification.choose.comp
    ⟨fun e ↦ (e, 0), continuous_id.prodMk continuous_const⟩

private theorem extendedParameter_coe (s : ℝ) :
    extendedParameter (s : EReal) = stripParameter s :=
  parameter_compactification.choose_spec.1 s 0

private theorem extendedParameter_bot : extendedParameter ⊥ = chordStart :=
  parameter_compactification.choose_spec.2.1 0

private theorem extendedParameter_top : extendedParameter ⊤ = chordFinish :=
  parameter_compactification.choose_spec.2.2 0

private theorem stripParameter_mem_Ioo (s : ℝ) :
    (stripParameter s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have habs : |s| < Real.sqrt (1 + s ^ 2) := by
    by_contra! h
    have h' := sq_le_sq' (show -|s| ≤ Real.sqrt (1 + s ^ 2) from
      (neg_nonpos.mpr (abs_nonneg s)).trans hs.le) h
    rw [sq_abs, Real.sq_sqrt (by positivity)] at h'
    linarith
  have h₀ : -1 < s / Real.sqrt (1 + s ^ 2) :=
    (lt_div_iff₀ hs).2 (by linarith [(abs_lt.mp habs).1])
  have h₁ : s / Real.sqrt (1 + s ^ 2) < 1 :=
    (div_lt_iff₀ hs).2 (by linarith [(abs_lt.mp habs).2])
  change (1 + s / Real.sqrt (1 + s ^ 2)) / 2 ∈ Ioo 0 1
  exact ⟨by linarith, by linarith⟩

private theorem stripParameter_injective : Injective stripParameter := by
  intro s t h
  have hs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ht : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  have he := congrArg Subtype.val h
  change (1 + s / Real.sqrt (1 + s ^ 2)) / 2 =
    (1 + t / Real.sqrt (1 + t ^ 2)) / 2 at he
  have hfrac : s / Real.sqrt (1 + s ^ 2) = t / Real.sqrt (1 + t ^ 2) := by linarith
  have hmul := (div_eq_div_iff hs.ne' ht.ne').mp hfrac
  have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hmul
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ 1 + s ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 by positivity)] at hsq
  have hst : s ^ 2 = t ^ 2 := by nlinarith
  rw [← hst] at hmul
  exact mul_right_cancel₀ hs.ne' hmul

private theorem stripParameter_ne_start (s : ℝ) : stripParameter s ≠ chordStart :=
  fun h ↦ (stripParameter_mem_Ioo s).1.ne' (congrArg Subtype.val h)

private theorem stripParameter_ne_finish (s : ℝ) : stripParameter s ≠ chordFinish :=
  fun h ↦ (stripParameter_mem_Ioo s).2.ne (congrArg Subtype.val h)

private theorem extendedParameter_injective : Injective extendedParameter := by
  have h₀ : chordStart ≠ chordFinish := by
    intro h
    exact zero_ne_one (congrArg Subtype.val h)
  intro a b
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp only [extendedParameter_bot, extendedParameter_top, extendedParameter_coe]
  · exact fun _ ↦ trivial
  · intro h
    exact (stripParameter_ne_start _ h.symm).elim
  · intro h
    exact (h₀ h).elim
  · intro h
    exact (stripParameter_ne_start _ h).elim
  · intro h
    exact congrArg ((↑) : ℝ → EReal) (stripParameter_injective h)
  · intro h
    exact (stripParameter_ne_finish _ h).elim
  · intro h
    exact (h₀ h.symm).elim
  · intro h
    exact (stripParameter_ne_finish _ h.symm).elim
  · exact fun _ ↦ trivial

private theorem extendedParameter_surjective : Surjective extendedParameter := by
  have hc : IsClosed (range extendedParameter) :=
    (isCompact_range extendedParameter.continuous).isClosed
  have hd : range stripParameter ⊆ range extendedParameter := by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s : EReal), extendedParameter_coe s⟩
  intro r
  exact closure_minimal hd hc (denseRange_stripParameter r)

/-- The horizontal coordinate of the native closed square, including both ends. -/
def stripEndHomeomorph : EReal ≃ₜ ChordInterval :=
  (Equiv.ofBijective extendedParameter ⟨extendedParameter_injective,
    extendedParameter_surjective⟩).toHomeomorphOfContinuousClosed
      extendedParameter.continuous
      (fun _s hs ↦ (hs.isCompact.image extendedParameter.continuous).isClosed)

theorem stripEndHomeomorph_coe (s : ℝ) :
    stripEndHomeomorph (s : EReal) = stripParameter s := extendedParameter_coe s

theorem stripEndHomeomorph_bot : stripEndHomeomorph ⊥ = chordStart := extendedParameter_bot

theorem stripEndHomeomorph_top : stripEndHomeomorph ⊤ = chordFinish := extendedParameter_top

variable {E : Type} [NormedAddCommGroup E]

private theorem two_sided_uniform_of_vanishing
    (f : C₀({z : ℝ × ℝ // z ∈ Floer.closedStrip}, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, ∀ (s : ℝ) (t : ChordInterval), (s < a ∨ b < s) →
      dist (f ⟨(s, (t : ℝ)), t.property⟩) 0 < ε := by
  obtain ⟨K, hK, hKt⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp (zero_at_infty f) ε hε)
  let proj : {z : ℝ × ℝ // z ∈ Floer.closedStrip} → ℝ := fun z ↦ z.val.1
  have hB := (hK.image (continuous_fst.comp continuous_subtype_val : Continuous proj)).isBounded
  obtain ⟨a, ha⟩ := hB.bddBelow
  obtain ⟨b, hb⟩ := hB.bddAbove
  refine ⟨a, b, fun s t hs ↦ hKt ?_⟩
  intro hz
  have hz' : s ∈ proj '' K := ⟨⟨(s, (t : ℝ)), t.property⟩, hz, rfl⟩
  rcases hs with h | h
  · exact h.not_ge (ha hz')
  · exact h.not_ge (hb hz')

/-- Every vanishing closed-strip value extends to the actual native compactified
square with the same sup bound and both vertical edges zero. -/
theorem exists_stripValueCompactification
    (f : C₀({z : ℝ × ℝ // z ∈ Floer.closedStrip}, E)) :
    ∃ F : C(ChordInterval × ChordInterval, E),
      (∀ s : ℝ, ∀ t : ChordInterval,
        F (stripParameter s, t) = f ⟨(s, (t : ℝ)), t.property⟩) ∧
      (∀ t : ChordInterval, F (chordStart, t) = 0) ∧
      (∀ t : ChordInterval, F (chordFinish, t) = 0) ∧
      ∀ z, ‖F z‖ ≤ ‖f‖ := by
  let jet (z : ℝ × ℝ) : E := f ⟨(z.1, chordParameter z.2), (chordParameter z.2).property⟩
  have hjet (s : ℝ) (t : ChordInterval) :
      jet (s, (t : ℝ)) = f ⟨(s, (t : ℝ)), t.property⟩ := by
    apply congrArg f
    apply Subtype.ext
    exact Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
  have hcont : Continuous jet := (map_continuous f).comp
    ((continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))).subtype_mk _)
  have ht (ε : ℝ) (hε : 0 < ε) :
      ∃ a b, ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, (s < a ∨ b < s) →
        dist (jet (s, t)) 0 < ε := by
    obtain ⟨a, b, hab⟩ := two_sided_uniform_of_vanishing f hε
    exact ⟨a, b, fun s t ht hs ↦ (hjet s ⟨t, ht⟩).symm ▸ hab s ⟨t, ht⟩ hs⟩
  have hbot : TendstoUniformlyOn (fun s t ↦ jet (s, t)) (fun _ ↦ 0) atBot
      (Icc (0 : ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨a, _, ha⟩ := ht ε hε
    filter_upwards [eventually_lt_atBot a] with s hs t htm
    simpa only [dist_comm] using ha s t htm (Or.inl hs)
  have htop : TendstoUniformlyOn (fun s t ↦ jet (s, t)) (fun _ ↦ 0) atTop
      (Icc (0 : ℝ) 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨_, b, hb⟩ := ht ε hε
    filter_upwards [eventually_gt_atTop b] with s hs t htm
    simpa only [dist_comm] using hb s t htm (Or.inr hs)
  obtain ⟨F, hF, hFbot, hFtop⟩ :=
    exists_continuous_stripCompactification hcont.continuousOn hbot htop
  let H : C(ChordInterval, EReal) :=
    ⟨stripEndHomeomorph.symm, stripEndHomeomorph.symm.continuous⟩
  have hH (s : ℝ) : H (stripParameter s) = (s : EReal) :=
    stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm
  have hHbot : H chordStart = ⊥ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm
  have hHtop : H chordFinish = ⊤ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm
  refine ⟨F.comp (H.prodMap (ContinuousMap.id _)), fun s t ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_, fun ⟨s, t⟩ ↦ ?_⟩
  · change F (H (stripParameter s), t) = _
    rw [hH, hF, hjet]
  · change F (H chordStart, t) = 0
    rw [hHbot, hFbot]
  · change F (H chordFinish, t) = 0
    rw [hHtop, hFtop]
  · change ‖F (H s, t)‖ ≤ ‖f‖
    generalize H s = w
    induction w using EReal.rec with
    | bot => rw [hFbot, norm_zero]; exact norm_nonneg _
    | top => rw [hFtop, norm_zero]; exact norm_nonneg _
    | coe a =>
      rw [hF, hjet, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact f.toBCF.norm_coe_le_norm _

end JainFirst.NativeInterface.V2
