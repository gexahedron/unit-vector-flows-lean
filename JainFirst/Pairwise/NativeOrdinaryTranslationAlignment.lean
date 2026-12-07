module

public import JainFirst.Floer.StripFiniteWindowSeparation
public import JainFirst.Unconditional.StageGluing.Recovery.General

/-!
# Translation alignment for the original ordinary-stage recoveries

Any two long-neck recoveries of the same original retained pair that
coincide after translation have close left and right component positions.
The proof uses the actual uniform estimates on the full exterior regions,
and the finite-window separation of the two original nonstationary strips.

All stages, including the empty stage, use the same argument. Neither a
proper-stage chart, continuity of the correction choices, a phase condition,
an index formula, nor a new recovery is assumed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace PairCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ} {W : RetainedFrames G φ hw u v}
  (C : PairCorrectionFamily W)

/-- The literal native maps of the supplied original correction family
converge uniformly on both entire exterior regions. The threshold may
increase; the corrections, frame family, weight and full chords stay fixed. -/
theorem eventually_native_outer_displacement {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : C.threshold ≤ R,
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
        dist (stripMap (C.nativeStrip R hR).map z)
          (stripMap u.map (z + (R, 0))) < ε) ∧
      (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
        dist (stripMap (C.nativeStrip R hR).map z)
          (stripMap v.map (z - (R, 0))) < ε) := by
  obtain ⟨η, hη, hOuter⟩ := retainedZero_outer_displacement G φ W hε
  have hExp₀ : Tendsto (fun R : ℝ ↦ Real.exp (-(C.rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop C.rate_pos)
  have hExp : Tendsto (fun R : ℝ ↦ C.constant * Real.exp (-(C.rate * R))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp₀.const_mul C.constant
  filter_upwards [hExp.eventually (gt_mem_nhds hη)] with R hSmall hR
  exact hOuter R (C.frames_start_le.trans hR) (C.correction R hR)
    (C.correction_mem_region R hR) (C.sectionMap_correction R hR)
    ((C.correction_norm_le R hR).trans_lt hSmall)

/-- Equality after any physical translation localizes both component
positions. If the identifying translation is `a`, the relative shifts are
`ℓ - k - a` on the left and `ℓ - k + a` on the right, with the original
physical splice convention. No calibrated neck readout is supplied. -/
theorem exists_native_translation_alignment (hu : u.Nonstationary) (hv : v.Nonstationary)
    {ηL ηR : ℝ} (hηL : 0 < ηL) (hηR : 0 < ηR) :
    ∃ N : ℝ, ∃ hN : C.threshold ≤ N,
      ∀ (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k), ∀ a : ℝ,
        (C.nativeStrip ℓ (hN.trans hℓ)).map =
          compactStripShift a (C.nativeStrip k (hN.trans hk)).map →
        |ℓ - k - a| < ηL ∧ |ℓ - k + a| < ηR := by
  obtain ⟨BL, _, dL, hdL, hDetectL⟩ := u.exists_finiteWindow_translation_small hu hηL
  obtain ⟨BR, _, dR, hdR, hDetectR⟩ := v.exists_finiteWindow_translation_small hv hηR
  let ε : ℝ := min dL dR / 3
  have hε : 0 < ε := div_pos (lt_min hdL hdR) (by norm_num)
  have hεL : 2 * ε < dL := by
    dsimp only [ε]
    linarith [min_le_left dL dR]
  have hεR : 2 * ε < dR := by
    dsimp only [ε]
    linarith [min_le_right dL dR]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (C.eventually_native_outer_displacement hε)
  let N : ℝ := max C.threshold (max (max (BL + 1) (BR + 1)) N₀)
  have hN : C.threshold ≤ N := le_max_left _ _
  have hLengthL (ℓ : ℝ) (hℓ : N ≤ ℓ) : BL + 1 ≤ ℓ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hℓ))
  have hLengthR (ℓ : ℝ) (hℓ : N ≤ ℓ) : BR + 1 ≤ ℓ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hℓ))
  have hOuter (ℓ : ℝ) (hℓ : N ≤ ℓ) :
      (∀ (s : ℝ) (t : ChordInterval), s ≤ -1 →
        dist ((C.nativeStrip ℓ (hN.trans hℓ)).map (stripParameter s, t))
          (u.map (stripParameter (s + ℓ), t)) < ε) ∧
      (∀ (s : ℝ) (t : ChordInterval), 1 ≤ s →
        dist ((C.nativeStrip ℓ (hN.trans hℓ)).map (stripParameter s, t))
          (v.map (stripParameter (s - ℓ), t)) < ε) := by
    have hWhole := hN₀ ℓ ((le_max_right _ _).trans ((le_max_right _ _).trans hℓ))
      (hN.trans hℓ)
    constructor
    · intro s t hs
      have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
      have hz : (s, (t : ℝ)) ∈ Floer.closedStrip := t.property
      simpa only [stripMap, Prod.fst_add, Prod.snd_add, add_zero, ht] using
        hWhole.1 (s, (t : ℝ)) hz hs
    · intro s t hs
      have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
      have hz : (s, (t : ℝ)) ∈ Floer.closedStrip := t.property
      simpa only [stripMap, Prod.fst_sub, Prod.snd_sub, sub_zero, ht] using
        hWhole.2 (s, (t : ℝ)) hz hs
  have hNonnegative (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k)
      (a : ℝ) (ha : 0 ≤ a)
      (hEq : (C.nativeStrip ℓ (hN.trans hℓ)).map =
        compactStripShift a (C.nativeStrip k (hN.trans hk)).map) :
      |ℓ - k - a| < ηL ∧ |ℓ - k + a| < ηR := by
    obtain ⟨hCL, hCR⟩ := hOuter ℓ hℓ
    obtain ⟨hDL, hDR⟩ := hOuter k hk
    have hShift (s : ℝ) (t : ChordInterval) :
        (C.nativeStrip ℓ (hN.trans hℓ)).map (stripParameter s, t) =
          (C.nativeStrip k (hN.trans hk)).map (stripParameter (s + a), t) := by
      rw [hEq, compactStripShift_finite]
    constructor
    · apply hDetectL (ℓ - k - a)
      intro s hs t
      have hFirst := hCL (s - k - a) t (by linarith [(abs_le.mp hs).2, hLengthL k hk])
      have hSecond := hDL (s - k) t (by linarith [(abs_le.mp hs).2, hLengthL k hk])
      have hTarget : s - k - a + ℓ = s + (ℓ - k - a) := by ring
      rw [hTarget] at hFirst
      rw [sub_add_cancel] at hSecond
      have hRead : (C.nativeStrip ℓ (hN.trans hℓ)).map (stripParameter (s - k - a), t) =
          (C.nativeStrip k (hN.trans hk)).map (stripParameter (s - k), t) := by
        simpa only [sub_add_cancel] using hShift (s - k - a) t
      calc
        dist (u.map (stripParameter (s + (ℓ - k - a)), t)) (u.map (stripParameter s, t)) ≤
          dist (u.map (stripParameter (s + (ℓ - k - a)), t))
              ((C.nativeStrip ℓ (hN.trans hℓ)).map (stripParameter (s - k - a), t)) +
            dist ((C.nativeStrip ℓ (hN.trans hℓ)).map (stripParameter (s - k - a), t))
              (u.map (stripParameter s, t)) := dist_triangle _ _ _
        _ < ε + ε := add_lt_add (by simpa only [dist_comm] using hFirst)
          (by rw [hRead]; exact hSecond)
        _ < dL := by linarith
    · apply hDetectR (ℓ - k + a)
      intro s hs t
      have hFirst := hCR (s + ℓ) t (by linarith [(abs_le.mp hs).1, hLengthR ℓ hℓ])
      have hSecond := hDR (s + ℓ + a) t (by linarith [(abs_le.mp hs).1, hLengthR ℓ hℓ])
      have hTarget : s + ℓ + a - k = s + (ℓ - k + a) := by ring
      rw [add_sub_cancel_right] at hFirst
      rw [hTarget] at hSecond
      have hRead := hShift (s + ℓ) t
      calc
        dist (v.map (stripParameter (s + (ℓ - k + a)), t)) (v.map (stripParameter s, t)) ≤
          dist (v.map (stripParameter (s + (ℓ - k + a)), t))
              ((C.nativeStrip k (hN.trans hk)).map (stripParameter (s + ℓ + a), t)) +
            dist ((C.nativeStrip k (hN.trans hk)).map (stripParameter (s + ℓ + a), t))
              (v.map (stripParameter s, t)) := dist_triangle _ _ _
        _ < ε + ε := add_lt_add (by simpa only [dist_comm] using hSecond)
          (by rw [← hRead]; exact hFirst)
        _ < dR := by linarith
  refine ⟨N, hN, fun ℓ k hℓ hk a hEq ↦ ?_⟩
  by_cases ha : 0 ≤ a
  · exact hNonnegative ℓ k hℓ hk a ha hEq
  · have hInverse : (C.nativeStrip k (hN.trans hk)).map =
        compactStripShift (-a) (C.nativeStrip ℓ (hN.trans hℓ)).map := by
      rw [hEq, ← compactStripShift_add, neg_add_cancel, compactStripShift_zero]
    have hBoth := hNonnegative k ℓ hk hℓ (-a)
      (neg_pos.mpr (lt_of_not_ge ha)).le hInverse
    have hLeft : k - ℓ - -a = -(ℓ - k - a) := by ring
    have hRight : k - ℓ + -a = -(ℓ - k + a) := by ring
    simpa only [hLeft, hRight, abs_neg] using hBoth

end PairCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery
