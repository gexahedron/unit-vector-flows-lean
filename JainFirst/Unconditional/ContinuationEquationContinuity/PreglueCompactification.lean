module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates

/-!
# Continuity of a parameterized compactified strip

The continuation preglues retain their two complete chord faces.  Joint continuity
on the physical closed strip therefore has to be extended across those faces,
uniformly near a finite parameter.  The cut positions below may vary with the
parameter, as they do for a continuation breaking whose window is at `-R / 2`
or `R / 2`.  No convergence statement at an infinite neck is used.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {T M : Type} [TopologicalSpace T] [MetricSpace M]

/-- Joint continuity of a strip compactification with parameter-dependent
cut positions and parameter-dependent complete end maps. -/
theorem continuous_parametric_compactifyStrip
    (f : T → Point → M) (a b : T → C(Square, M)) (c₁ c₂ : T → ℝ)
    (hf : ContinuousOn (fun p : T × Point ↦ f p.1 p.2)
      (univ ×ˢ Floer.closedStrip))
    (ha : Continuous a) (hb : Continuous b) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hleft : ∀ t z, z ∈ Floer.closedStrip → z.1 ≤ c₁ t → f t z = stripMap (a t) z)
    (hright : ∀ t z, z ∈ Floer.closedStrip → c₂ t ≤ z.1 → f t z = stripMap (b t) z) :
    Continuous (fun p : T × Square ↦ compactifyStrip (f p.1) (a p.1) (b p.1) p.2) := by
  have hfin (q : T × Square) :
      (V4.finiteStripParameter q.2.1, (q.2.2 : ℝ)) ∈ Floer.closedStrip := q.2.2.property
  have hread (g : C(Square, M)) (q : Square) (hq : (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
      stripMap g (V4.finiteStripParameter q.1, (q.2 : ℝ)) = g q := by
    change g (stripParameter (V4.finiteStripParameter q.1), chordParameter (q.2 : ℝ)) = g q
    rw [V4.stripParameter_finiteStripParameter q.1 hq,
      show chordParameter (q.2 : ℝ) = q.2 from projIcc_val zero_le_one q.2]
  have hfst : Continuous (fun q : T × Square ↦ (q.2.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd.fst
  have hcut₁ : Continuous (fun q : T × Square ↦ (stripParameter (c₁ q.1) : ℝ)) :=
    continuous_subtype_val.comp (continuous_stripParameter.comp (hc₁.comp continuous_fst))
  have hcut₂ : Continuous (fun q : T × Square ↦ (stripParameter (c₂ q.1) : ℝ)) :=
    continuous_subtype_val.comp (continuous_stripParameter.comp (hc₂.comp continuous_fst))
  have hleftEval : Continuous (fun q : T × Square ↦ a q.1 q.2) :=
    continuous_eval.comp ((ha.comp continuous_fst).prodMk continuous_snd)
  have hrightEval : Continuous (fun q : T × Square ↦ b q.1 q.2) :=
    continuous_eval.comp ((hb.comp continuous_fst).prodMk continuous_snd)
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : (p.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  · have hO : IsOpen {q : T × Square | (q.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1} :=
      isOpen_Ioo.preimage hfst
    have hg : ContinuousOn (fun q : T × Square ↦
        f q.1 (V4.finiteStripParameter q.2.1, (q.2.2 : ℝ)))
        {q : T × Square | (q.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      refine hf.comp (continuous_fst.continuousOn.prodMk (ContinuousOn.prodMk ?_ ?_))
        (fun q _ ↦ ⟨mem_univ _, hfin q⟩)
      · exact (V4.contDiffOn_finiteStripParameter (n := 0)).continuousOn.comp hfst.continuousOn
          (fun q hq ↦ hq)
      · exact (continuous_subtype_val.comp continuous_snd.snd).continuousOn
    have heq : (fun q : T × Square ↦ compactifyStrip (f q.1) (a q.1) (b q.1) q.2)
        =ᶠ[𝓝 p] fun q ↦ f q.1 (V4.finiteStripParameter q.2.1, (q.2.2 : ℝ)) := by
      filter_upwards [hO.mem_nhds hp] with q hq
      simp only [compactifyStrip, hq, ↓reduceIte]
    exact (hg.continuousAt (hO.mem_nhds hp)).congr heq.symm
  by_cases hp0 : (p.2.1 : ℝ) ≤ 0
  · have hO : IsOpen {q : T × Square | (q.2.1 : ℝ) < (stripParameter (c₁ q.1) : ℝ)} :=
      isOpen_lt hfst hcut₁
    have hpO : p ∈ {q : T × Square | (q.2.1 : ℝ) < (stripParameter (c₁ q.1) : ℝ)} :=
      lt_of_le_of_lt hp0 (V4.stripParameter_val_mem_Ioo (c₁ p.1)).1
    have heq : (fun q : T × Square ↦ compactifyStrip (f q.1) (a q.1) (b q.1) q.2)
        =ᶠ[𝓝 p] fun q ↦ a q.1 q.2 := by
      filter_upwards [hO.mem_nhds hpO] with q hq
      by_cases hqi : (q.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [compactifyStrip, hqi, ↓reduceIte]
        have hlt : stripParameter (V4.finiteStripParameter q.2.1) < stripParameter (c₁ q.1) := by
          rw [V4.stripParameter_finiteStripParameter q.2.1 hqi]
          exact hq
        rw [hleft q.1 _ (hfin q) (stripParameter_strictMono.lt_iff_lt.mp hlt).le,
          hread (a q.1) q.2 hqi]
      · have hq0 : (q.2.1 : ℝ) ≤ 0 := by
          by_contra hcon
          exact hqi ⟨lt_of_not_ge hcon,
            lt_trans hq (V4.stripParameter_val_mem_Ioo (c₁ q.1)).2⟩
        simp only [compactifyStrip, hqi, hq0, ↓reduceIte]
    exact hleftEval.continuousAt.congr heq.symm
  · have hp1 : 1 ≤ (p.2.1 : ℝ) := by
      by_contra hcon
      exact hp ⟨lt_of_not_ge hp0, lt_of_not_ge hcon⟩
    have hO : IsOpen {q : T × Square | (stripParameter (c₂ q.1) : ℝ) < (q.2.1 : ℝ)} :=
      isOpen_lt hcut₂ hfst
    have hpO : p ∈ {q : T × Square | (stripParameter (c₂ q.1) : ℝ) < (q.2.1 : ℝ)} :=
      lt_of_lt_of_le (V4.stripParameter_val_mem_Ioo (c₂ p.1)).2 hp1
    have heq : (fun q : T × Square ↦ compactifyStrip (f q.1) (a q.1) (b q.1) q.2)
        =ᶠ[𝓝 p] fun q ↦ b q.1 q.2 := by
      filter_upwards [hO.mem_nhds hpO] with q hq
      by_cases hqi : (q.2.1 : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [compactifyStrip, hqi, ↓reduceIte]
        have hlt : stripParameter (c₂ q.1) < stripParameter (V4.finiteStripParameter q.2.1) := by
          rw [V4.stripParameter_finiteStripParameter q.2.1 hqi]
          exact hq
        rw [hright q.1 _ (hfin q) (stripParameter_strictMono.lt_iff_lt.mp hlt).le,
          hread (b q.1) q.2 hqi]
      · have hq0 : ¬ (q.2.1 : ℝ) ≤ 0 := fun h ↦
          absurd (lt_of_lt_of_le (V4.stripParameter_val_mem_Ioo (c₂ q.1)).1 hq.le)
            (not_lt.mpr h)
        simp only [compactifyStrip, hqi, hq0, ↓reduceIte]
    exact hrightEval.continuousAt.congr heq.symm

end JainFirst.Unconditional.ContinuationEquationContinuity
