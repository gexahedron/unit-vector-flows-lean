module

public import JainFirst.StripEndConvergence
public import JainFirst.StripCompactnessRescaling
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! # The original native compactification of a shrinking-slice limit -/

public noncomputable section

open Complex Filter Function Set Topology
open scoped Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- The complex point for the literal native strip coordinate. -/
theorem equivRealProdCLM_symm_eq_stripPoint (s t : ℝ) :
    Complex.equivRealProdCLM.symm (s, t) = (s : ℂ) + t • Complex.I := by
  apply Complex.equivRealProdCLM.injective
  rw [Complex.equivRealProdCLM.apply_symm_apply]
  apply Prod.ext <;> simp [Complex.real_smul]

/-- A continuous closed-strip limit with uniformly shrinking tails
compactifies on the literal native square. The two end points are actual
intersections of the two boundary supports. -/
theorem exists_nativeStrip_limit_compactification {M : Type} [MetricSpace M]
    {L₀ L₁ : Set M} (h₀ : IsCompact L₀) (h₁ : IsClosed L₁)
    (hdisc : IsDiscrete (L₀ ∩ L₁)) {v : ℂ → M} (hv : ContinuousOn v complexStrip)
    (hv₀ : ∀ z : ℂ, z.im = 0 → v z ∈ L₀) (hv₁ : ∀ z : ℂ, z.im = 1 → v z ∈ L₁)
    (hw : ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (v ((s : ℂ) + t • Complex.I)) (v (s : ℂ)) < ε) :
    ∃ (xMinus xPlus : M) (V : C(ChordInterval × ChordInterval, M)),
      xMinus ∈ L₀ ∩ L₁ ∧ xPlus ∈ L₀ ∩ L₁ ∧
      (∀ s : ℝ, ∀ t : ChordInterval,
        V (stripParameter s, t) = v (Complex.equivRealProdCLM.symm (s, (t : ℝ)))) ∧
      (∀ t : ChordInterval, V (chordStart, t) = xMinus) ∧
      ∀ t : ChordInterval, V (chordFinish, t) = xPlus := by
  let f (z : ℝ × ℝ) := v (Complex.equivRealProdCLM.symm z)
  have hf : ContinuousOn f closedStrip := hv.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
    (fun z hz ↦ by
      change (Complex.equivRealProdCLM.symm z).im ∈ Icc (0 : ℝ) 1
      exact hz)
  have hline : Continuous (fun s : ℝ ↦ f (s, 0)) :=
    continuousOn_univ.1 (hf.comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))).continuousOn
      (fun s _ ↦ show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩))
  have hf₀ (s : ℝ) : f (s, 0) ∈ L₀ := hv₀ _ (by rfl)
  have hf₁ (s : ℝ) : f (s, 1) ∈ L₁ := hv₁ _ (by rfl)
  have hwidth (ε : ℝ) (hε : 0 < ε) :
      ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
        dist (f (s, t)) (f (s, 0)) < ε := by
    obtain ⟨R, hR⟩ := hw ε hε
    refine ⟨R, fun s hs t ht ↦ ?_⟩
    simpa only [f, equivRealProdCLM_symm_eq_stripPoint, zero_smul, add_zero] using hR s hs t ht
  have htop (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1, dist (f (s, t)) (f (s, 0)) < ε := by
    obtain ⟨R, hR⟩ := hwidth ε hε
    filter_upwards [eventually_ge_atTop (max R 0)] with s hs t ht
    rw [← abs_of_nonneg ((le_max_right _ _).trans hs)] at hs
    exact hR s ((le_max_left _ _).trans hs) t ht
  have hbot (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ s : ℝ in atBot, ∀ t ∈ Icc (0 : ℝ) 1, dist (f (s, t)) (f (s, 0)) < ε := by
    obtain ⟨R, hR⟩ := hwidth ε hε
    filter_upwards [eventually_le_atBot (min (-R) 0)] with s hs t ht
    apply hR s _ t ht
    rw [abs_of_nonpos (hs.trans (min_le_right _ _))]
    exact le_neg.1 (hs.trans (min_le_left _ _))
  obtain ⟨xPlus, hxPlus, hPlus⟩ := exists_strip_tendstoUniformlyOn_atTop_of_sliceWidth
    h₀ h₁ hdisc hline hf₀ hf₁ htop
  obtain ⟨xMinus, hxMinus, hMinus⟩ := exists_strip_tendstoUniformlyOn_atBot_of_sliceWidth
    h₀ h₁ hdisc hline hf₀ hf₁ hbot
  obtain ⟨F, hF, hFbot, hFtop⟩ := exists_continuous_stripCompactification
    (hf.mono (fun _ h ↦ h.2)) hMinus hPlus
  let H : C(ChordInterval, EReal) := ⟨NativeInterface.V2.stripEndHomeomorph.symm,
    NativeInterface.V2.stripEndHomeomorph.symm.continuous⟩
  have hH (s : ℝ) : H (stripParameter s) = (s : EReal) :=
    NativeInterface.V2.stripEndHomeomorph.symm_apply_eq.mpr
      (NativeInterface.V2.stripEndHomeomorph_coe s).symm
  have hHbot : H chordStart = ⊥ := NativeInterface.V2.stripEndHomeomorph.symm_apply_eq.mpr
    NativeInterface.V2.stripEndHomeomorph_bot.symm
  have hHtop : H chordFinish = ⊤ := NativeInterface.V2.stripEndHomeomorph.symm_apply_eq.mpr
    NativeInterface.V2.stripEndHomeomorph_top.symm
  refine ⟨xMinus, xPlus, F.comp (H.prodMap (ContinuousMap.id _)), hxMinus, hxPlus, ?_, ?_, ?_⟩
  · intro s t
    change F (H (stripParameter s), t) = f (s, (t : ℝ))
    rw [hH, hF]
  · intro t
    change F (H chordStart, t) = xMinus
    rw [hHbot, hFbot]
  · intro t
    change F (H chordFinish, t) = xPlus
    rw [hHtop, hFtop]

end JainFirst.Floer
