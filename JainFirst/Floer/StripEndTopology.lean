module

public import JainFirst.Floer.StripParameterTopology
public import JainFirst.Floer.StripParameterInverse
public import JainFirst.StripEndConvergence

/-!
# The native compact square from uniform limits

This is the topology used by the existing native stationary-strip compactification,
now available without its sphere-geometry imports.  The horizontal coordinate is
exactly `Floer.stripParameter`, and the finite inverse is the existing native one.
-/

public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Floer

private theorem parameter_compactification :
    ∃ v : C(EReal × ChordInterval, ChordInterval),
      (∀ s : ℝ, ∀ t, v (s, t) = stripParameter s) ∧
        (∀ t, v (⊥, t) = chordStart) ∧ (∀ t, v (⊤, t) = chordFinish) := by
  exact exists_continuous_stripCompactification
    (continuous_stripParameter.comp continuous_fst).continuousOn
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
  fun h ↦ (V4.stripParameter_val_mem_Ioo s).1.ne' (congrArg Subtype.val h)

private theorem stripParameter_ne_finish (s : ℝ) : stripParameter s ≠ chordFinish :=
  fun h ↦ (V4.stripParameter_val_mem_Ioo s).2.ne (congrArg Subtype.val h)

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
  intro r
  by_cases h₀ : r = chordStart
  · exact ⟨⊥, extendedParameter_bot.trans h₀.symm⟩
  by_cases h₁ : r = chordFinish
  · exact ⟨⊤, extendedParameter_top.trans h₁.symm⟩
  have hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne r.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
     lt_of_le_of_ne r.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  exact ⟨(V4.finiteStripParameter r : EReal),
    (extendedParameter_coe _).trans (V4.stripParameter_finiteStripParameter r hr)⟩

/-- The actual native horizontal parameter, including both infinite ends. -/
def stripParameterHomeomorph : EReal ≃ₜ ChordInterval :=
  (Equiv.ofBijective extendedParameter ⟨extendedParameter_injective,
    extendedParameter_surjective⟩).toHomeomorphOfContinuousClosed
      extendedParameter.continuous
      (fun _s hs ↦ (hs.isCompact.image extendedParameter.continuous).isClosed)

@[simp] theorem stripParameterHomeomorph_coe (s : ℝ) :
    stripParameterHomeomorph (s : EReal) = stripParameter s := extendedParameter_coe s

@[simp] theorem stripParameterHomeomorph_bot :
    stripParameterHomeomorph ⊥ = chordStart := extendedParameter_bot

@[simp] theorem stripParameterHomeomorph_top :
    stripParameterHomeomorph ⊤ = chordFinish := extendedParameter_top

/-- A continuous strip with uniform constant ends has an actual native square map.
This constructs the compactification rather than asking for one as a hypothesis. -/
theorem exists_compactifiedStripMap {M : Type*} [MetricSpace M]
    {u : ℝ × ℝ → M} {xMinus xPlus : M}
    (hu : ContinuousOn u closedStrip)
    (hMinus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xMinus)
      atBot (Icc (0 : ℝ) 1))
    (hPlus : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ xPlus)
      atTop (Icc (0 : ℝ) 1)) :
    ∃ v : C(ChordInterval × ChordInterval, M),
      (∀ s : ℝ, ∀ t : ChordInterval, v (stripParameter s, t) = u (s, t)) ∧
      (∀ t, v (chordStart, t) = xMinus) ∧
      (∀ t, v (chordFinish, t) = xPlus) := by
  have hu' : ContinuousOn u (univ ×ˢ Icc (0 : ℝ) 1) := by
    exact hu.mono (fun _ hz ↦ hz.2)
  obtain ⟨F, hF, hFbot, hFtop⟩ :=
    exists_continuous_stripCompactification hu' hMinus hPlus
  let H : C(ChordInterval, EReal) :=
    ⟨stripParameterHomeomorph.symm, stripParameterHomeomorph.symm.continuous⟩
  have hH (s : ℝ) : H (stripParameter s) = (s : EReal) :=
    stripParameterHomeomorph.symm_apply_eq.mpr (stripParameterHomeomorph_coe s).symm
  have hHbot : H chordStart = ⊥ :=
    stripParameterHomeomorph.symm_apply_eq.mpr stripParameterHomeomorph_bot.symm
  have hHtop : H chordFinish = ⊤ :=
    stripParameterHomeomorph.symm_apply_eq.mpr stripParameterHomeomorph_top.symm
  refine ⟨F.comp (H.prodMap (ContinuousMap.id _)), fun s t ↦ ?_,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · change F (H (stripParameter s), t) = _
    rw [hH, hF]
  · change F (H chordStart, t) = _
    rw [hHbot, hFbot]
  · change F (H chordFinish, t) = _
    rw [hHtop, hFtop]

end JainFirst.Floer
