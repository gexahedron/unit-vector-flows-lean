module

public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import JainFirst.StripEndConvergence

/-! An exponential coordinate on the actual compactified longitudinal interval. -/

public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Floer.UnaryStrip

open NativeInterface.V2 (stripEndHomeomorph stripEndHomeomorph_coe
  stripEndHomeomorph_bot stripEndHomeomorph_top)

set_option backward.isDefEq.respectTransparency false

private def compactLengthOnStrip (s : ℝ) : ℝ :=
  (1 + Real.exp (-Real.pi * s))⁻¹

private theorem compactLengthOnStrip_mem (s : ℝ) :
    compactLengthOnStrip s ∈ Ioo (0 : ℝ) 1 := by
  have hp := Real.exp_pos (-Real.pi * s)
  refine ⟨inv_pos.2 (by linarith), ?_⟩
  exact inv_lt_one_of_one_lt₀ (by linarith)

private theorem exists_compactLength :
    ∃ f : C(ChordInterval, ChordInterval),
      (∀ s : ℝ, (f (stripParameter s) : ℝ) = compactLengthOnStrip s) ∧
      f chordStart = chordStart ∧ f chordFinish = chordFinish := by
  have h : Continuous compactLengthOnStrip := by
    unfold compactLengthOnStrip
    have hc : Continuous (fun s : ℝ ↦ 1 + Real.exp (-Real.pi * s)) := by fun_prop
    exact hc.inv₀ (fun s ↦ (add_pos zero_lt_one (Real.exp_pos (-Real.pi * s))).ne')
  have hExpMinus : Tendsto (fun s : ℝ ↦ Real.exp (-Real.pi * s)) atBot atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atBot_of_neg (neg_neg_of_pos Real.pi_pos))
  have hExpPlus : Tendsto (fun s : ℝ ↦ Real.exp (-Real.pi * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  have hMinus : Tendsto compactLengthOnStrip atBot (𝓝 0) := by
    have he := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ (1 : ℝ) hExpMinus)
    exact he.congr (fun _ ↦ rfl)
  have hPlus : Tendsto compactLengthOnStrip atTop (𝓝 1) := by
    have he : Tendsto (fun s : ℝ ↦ 1 + Real.exp (-Real.pi * s)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hExpPlus
    unfold compactLengthOnStrip
    simpa only [add_zero, inv_one] using he.inv₀ (by norm_num)
  have hUniform {l : Filter ℝ} {v : ℝ} (hv : Tendsto compactLengthOnStrip l (𝓝 v)) :
      TendstoUniformlyOn (fun s (_ : ℝ) ↦ compactLengthOnStrip s)
        (fun _ ↦ v) l (Icc (0 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with s hs _ _
    simpa only [dist_comm] using hs
  obtain ⟨F, hf, hf₀, hf₁⟩ := exists_continuous_stripCompactification
    (u := compactLengthOnStrip ∘ Prod.fst) (h.comp continuous_fst).continuousOn
    (hUniform hMinus) (hUniform hPlus)
  have hF (s : EReal) : F (s, chordStart) ∈ Icc (0 : ℝ) 1 := by
    induction s using EReal.rec
    · simp [hf₀]
    · rw [hf]
      exact Ioo_subset_Icc_self (compactLengthOnStrip_mem _)
    · simp [hf₁]
  let f : C(ChordInterval, ChordInterval) :=
    ⟨fun t ↦ ⟨F (stripEndHomeomorph.symm t, chordStart), hF _⟩,
      (F.continuous.comp (stripEndHomeomorph.symm.continuous.prodMk continuous_const)).subtype_mk _⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s
    change F (stripEndHomeomorph.symm (stripParameter s), chordStart) = _
    rw [← stripEndHomeomorph_coe, Homeomorph.symm_apply_apply, hf]
    rfl
  · apply Subtype.ext
    change F (stripEndHomeomorph.symm chordStart, chordStart) = 0
    rw [← stripEndHomeomorph_bot, Homeomorph.symm_apply_apply, hf₀]
  · apply Subtype.ext
    change F (stripEndHomeomorph.symm chordFinish, chordStart) = 1
    rw [← stripEndHomeomorph_top, Homeomorph.symm_apply_apply, hf₁]

/-- Exponential compactification evaluated on the actual native interval. -/
def unaryCompactLength : C(ChordInterval, ChordInterval) :=
  Classical.choose exists_compactLength

theorem unaryCompactLength_stripParameter (s : ℝ) :
    (unaryCompactLength (stripParameter s) : ℝ) = (1 + Real.exp (-Real.pi * s))⁻¹ :=
  (Classical.choose_spec exists_compactLength).1 s

@[simp] theorem unaryCompactLength_start :
    unaryCompactLength chordStart = chordStart :=
  (Classical.choose_spec exists_compactLength).2.1

@[simp] theorem unaryCompactLength_finish :
    unaryCompactLength chordFinish = chordFinish :=
  (Classical.choose_spec exists_compactLength).2.2

end JainFirst.Floer.UnaryStrip
