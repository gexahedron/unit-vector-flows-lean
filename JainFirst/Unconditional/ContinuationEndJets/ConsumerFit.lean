module

public import JainFirst.Unconditional.ContinuationEndJets.Main

/-!
# Consumer-fit bridges for `continuation-analysis--sections` and `continuation-analysis--fredholm`

Compiles explicit bridges demonstrating that the conclusions of `ContinuationEndJets` directly
satisfy the downstream chart/section/Fredholm requirements at the retained common weight `δ`:

1. **Weighted exponential decay (`weighted_tail_decay_of_continuationStripFullEndJets`)**:
   for every `ContinuationStripFullEndJets u δ`, every smooth finite-dimensional readout `ι : M → V`,
   and every order `k : ℕ`, the `exp (δ * |s|)`-weighted jet norm decays exponentially at a strictly
   positive surplus rate `η > 0` (`rate - δ > 0`) on BOTH ends (`atTop` and `atBot`), and is
   uniformly bounded on both end rays (hence `W^{k,p}_δ`-bounded on the strip tails for all `p ≥ 1`).
2. **Global ambient first-jet bound (`global_firstJet_bound_of_continuationStripFullEndJets`)**:
   directly produces `∃ B ≥ 0, ∀ w ∈ closedStrip, ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip w‖ ≤ B`
   for every smooth finite-dimensional ambient readout `ι : M → V`, supplying the map-side global
   first-jet bound (and, together with the exponential end jets for `StripProductTransport`, the
   inputs to the feature-map `hB` bound of `HamiltonianImageContinuationTrineNativeSection.lean:118`).
3. **Weighted tail `L^p` integrability (`integrableOn_exp_tail_rpow`)**:
   shows that for any `p : ℝ` with `1 ≤ p` and any `η > 0`, `Real.exp (-η * |s|) ^ p` is
   integrable on both rays `Ici R ×ˢ Icc 0 1` and `Iic (-R) ×ˢ Icc 0 1`, directly connecting
   exponential tail bounds above `δ` to weighted `L^p` / `W^{1,p}` membership at weight `δ`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

section ConsumerFit

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Weighted exponential tail decay at the retained common weight `δ`: for every order `k` and
every smooth finite-dimensional readout `ι`, multiplying by `exp (δ * |s|)` still decays at a
strictly positive surplus rate `η > 0` on both ends. -/
theorem weighted_tail_decay_of_continuationStripFullEndJets
    {D : ContinuationData form} {lowerTrack upperTrack : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    {u : ContinuationStrip D lowerTrack upperTrack input output} {δ : ℝ}
    (hFull : ContinuationStripFullEndJets u δ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ι : M → V) (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (k : ℕ) :
    ∃ η > (0 : ℝ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      (∀ s t : ℝ, t ∈ Width → R ≤ s →
        Real.exp (δ * |s|) *
          ‖iteratedFDerivWithin ℝ k
            (fun z : Point ↦ ι (stripMap u.map z) - ι (input (chordParameter z.2)))
            closedStrip (s, t)‖ ≤ C * Real.exp (-η * |s|)) ∧
      (∀ s t : ℝ, t ∈ Width → s ≤ -R →
        Real.exp (δ * |s|) *
          ‖iteratedFDerivWithin ℝ k
            (fun z : Point ↦ ι (stripMap u.map z) - ι (output (chordParameter z.2)))
            closedStrip (s, t)‖ ≤ C * Real.exp (-η * |s|)) := by
  obtain ⟨rp, rn, _, _, hδp, hδn, hp, hn, _⟩ := hFull
  obtain ⟨Cp, Rp, hCp, hRp, hbp⟩ := hp.1 ι hι k
  obtain ⟨Cn, Rn, hCn, hRn, hbn⟩ := hn.1 ι hι k
  let η := min (rp - δ) (rn - δ)
  have hη : 0 < η := lt_min (sub_pos.mpr hδp) (sub_pos.mpr hδn)
  refine ⟨η, hη, max Cp Cn, max Rp Rn, hCp.trans (le_max_left _ _), hRp.trans (le_max_left _ _),
    ?_, ?_⟩
  · intro s t ht hs
    have h1 := hbp s t ht ((le_max_left Rp Rn).trans hs)
    have h2 : Real.exp (δ * |s|) * (Cp * Real.exp (-rp * |s|)) = Cp * Real.exp (-(rp - δ) * |s|) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have h3 : Real.exp (-(rp - δ) * |s|) ≤ Real.exp (-η * |s|) := by
      apply Real.exp_le_exp.2
      have hle : η ≤ rp - δ := min_le_left _ _
      nlinarith [abs_nonneg s]
    calc
      Real.exp (δ * |s|) * _ ≤ Real.exp (δ * |s|) * (Cp * Real.exp (-rp * |s|)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Cp * Real.exp (-(rp - δ) * |s|) := h2
      _ ≤ max Cp Cn * Real.exp (-η * |s|) :=
        mul_le_mul (le_max_left _ _) h3 (Real.exp_nonneg _) (hCp.trans (le_max_left _ _))
  · intro s t ht hs
    have h1 := hbn s t ht (hs.trans (neg_le_neg (le_max_right Rp Rn)))
    have h2 : Real.exp (δ * |s|) * (Cn * Real.exp (-rn * |s|)) = Cn * Real.exp (-(rn - δ) * |s|) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    have h3 : Real.exp (-(rn - δ) * |s|) ≤ Real.exp (-η * |s|) := by
      apply Real.exp_le_exp.2
      have hle : η ≤ rn - δ := min_le_right _ _
      nlinarith [abs_nonneg s]
    calc
      Real.exp (δ * |s|) * _ ≤ Real.exp (δ * |s|) * (Cn * Real.exp (-rn * |s|)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = Cn * Real.exp (-(rn - δ) * |s|) := h2
      _ ≤ max Cp Cn * Real.exp (-η * |s|) :=
        mul_le_mul (le_max_right _ _) h3 (Real.exp_nonneg _) (hCn.trans (le_max_right _ _))

/-- Direct extraction of the global ambient first-jet bound for any smooth finite-dimensional
readout `ι : M → V` (the map-side input toward the feature-map `hB` bound of
`HamiltonianImageContinuationTrineNativeSection.lean:118`). -/
theorem global_firstJet_bound_of_continuationStripFullEndJets
    {D : ContinuationData form} {lowerTrack upperTrack : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    {u : ContinuationStrip D lowerTrack upperTrack input output} {δ : ℝ}
    (hFull : ContinuationStripFullEndJets u δ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ι : M → V) (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) :
    ∃ B ≥ (0 : ℝ), ∀ w ∈ closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip w‖ ≤ B := by
  obtain ⟨_, _, _, _, _, _, _, _, hGlob⟩ := hFull
  exact hGlob.2 ι hι

/-- Exponentially decaying tails at any strictly positive surplus rate `η > 0` are integrable
on both half-strip tails (`Ici R ×ˢ Width` and `Iic (-R) ×ˢ Width`) for every exponent `p ≥ 1`. -/
theorem integrableOn_exp_tail_rpow {η p R : ℝ} (hη : 0 < η) (hp : 1 ≤ p) (hR : 0 ≤ R) :
    IntegrableOn (fun z : Point ↦ (Real.exp (-η * |z.1|)) ^ p) (Ici R ×ˢ Width) ∧
    IntegrableOn (fun z : Point ↦ (Real.exp (-η * |z.1|)) ^ p) (Iic (-R) ×ˢ Width) := by
  have hp_pos : 0 < p := by linarith
  have hηp : 0 < η * p := mul_pos hη hp_pos
  have hpos_ray : IntegrableOn (fun s : ℝ ↦ Real.exp (-(η * p) * s)) (Ici R) := by
    have h := integrableOn_exp_mul_Ioi (a := -(η * p)) (by linarith) R
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact h
  have hneg_ray : IntegrableOn (fun s : ℝ ↦ Real.exp ((η * p) * s)) (Iic (-R)) := by
    have h := integrableOn_exp_mul_Iic (a := η * p) hηp (-R)
    exact h
  have hwidth : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) Width :=
    integrableOn_const (by simp)
  constructor
  · have hprod : IntegrableOn (fun z : Point ↦ Real.exp (-(η * p) * z.1) * 1) (Ici R ×ˢ Width) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hpos_ray.mul_prod hwidth
    refine hprod.congr_fun (fun z hz ↦ ?_) (measurableSet_Ici.prod measurableSet_Icc)
    have hs : 0 ≤ z.1 := hR.trans hz.1
    dsimp only
    rw [mul_one, abs_of_nonneg hs, ← Real.exp_mul]
    congr 1
    ring
  · have hprod : IntegrableOn (fun z : Point ↦ Real.exp ((η * p) * z.1) * 1) (Iic (-R) ×ˢ Width) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hneg_ray.mul_prod hwidth
    refine hprod.congr_fun (fun z hz ↦ ?_) (measurableSet_Iic.prod measurableSet_Icc)
    have hs : z.1 ≤ 0 := hz.1.trans (neg_nonpos.mpr hR)
    dsimp only
    rw [mul_one, abs_of_nonpos hs, ← Real.exp_mul]
    congr 1
    ring

end ConsumerFit

end JainFirst.Unconditional.ContinuationEndJets
