module

public import JainFirst.Floer.StripFiniteWindowSeparation
public import JainFirst.Pairwise.NativeTrineRegionalFamilyValues

/-!
# Translation alignment of the original regional trine maps

Two original small regional zeros that agree after an arbitrary physical
translation have nearly the same two component positions.  The estimates
are uniform in both neck lengths and in the choice of zeros.

The proof uses the entire original exterior displacement estimates.  For
a nonnegative identifying translation, compare the right window of the
first map with the right exterior of the second, and the left window of
the second with the left exterior of the first.  Both comparisons stay in
their proper exterior, regardless of the size of the translation.  The
finite-window self-shift separation of the two original nonstationary
components forces the two relative shifts to be small.  Negative shifts
follow by exchanging the two supplied zeros.

No native recovery, phase equation, index, energy identity, or continuity
of a choice of zeros is assumed.  All maps, tubes, full chord paths and
the original weight and component representatives are retained.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Regional" ℓ:max => TrineRegionalZeroData L R ψ B I ℓ

/-- Equality after an arbitrary native longitudinal translation localizes
both original component positions, uniformly over all sufficiently long
necks and all regional zeros under the same vanishing norm envelope.

With `C₁.physicalMap = compactStripShift a C₂.physicalMap`, the literal
finite-coordinate equality is `C₁(s,t) = C₂(s+a,t)`.  Thus the two relative
component shifts are `ℓ - k - a` and `ℓ - k + a`, with the signs fixed by
the original left/right splice convention. -/
theorem TrineHeightGluingInverseFamily.exists_regionalZero_translation_alignment
    (hδ : 0 ≤ δ) {bound : ℝ → ℝ} (hBound : Tendsto bound atTop (𝓝 0))
    {ηL ηR : ℝ} (hηL : 0 < ηL) (hηR : 0 < ηR) :
    ∃ N : ℝ, ∀ (ℓ k : ℝ), N ≤ ℓ → N ≤ k →
      ∀ (C₁ : Regional ℓ) (C₂ : Regional k),
        ‖C₁.correction‖ ≤ bound ℓ → ‖C₂.correction‖ ≤ bound k →
          ∀ a : ℝ, C₁.physicalMap = compactStripShift a C₂.physicalMap →
            |ℓ - k - a| < ηL ∧ |ℓ - k + a| < ηR := by
  obtain ⟨BL, _, dL, hdL, hDetectL⟩ :=
    L.representative.exists_finiteWindow_translation_small L.nonstationary hηL
  obtain ⟨BR, _, dR, hdR, hDetectR⟩ :=
    R.representative.exists_finiteWindow_translation_small R.nonstationary hηR
  let ε : ℝ := min dL dR / 3
  have hε : 0 < ε := div_pos (lt_min hdL hdR) (by norm_num)
  have hεL : 2 * ε < dL := by
    dsimp only [ε]
    linarith [min_le_left dL dR]
  have hεR : 2 * ε < dR := by
    dsimp only [ε]
    linarith [min_le_right dL dR]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (I.eventually_regionalZero_outer_displacement hδ hBound hε)
  let N : ℝ := max (max (BL + 1) (BR + 1)) N₀
  have hLengthL (ℓ : ℝ) (hℓ : N ≤ ℓ) : BL + 1 ≤ ℓ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hℓ)
  have hLengthR (ℓ : ℝ) (hℓ : N ≤ ℓ) : BR + 1 ≤ ℓ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hℓ)
  have hOuter (ℓ : ℝ) (hℓ : N ≤ ℓ) (C : Regional ℓ)
      (hNorm : ‖C.correction‖ ≤ bound ℓ) :
      (∀ (s : ℝ) (t : ChordInterval), s ≤ -1 →
        dist (C.physicalMap (stripParameter s, t))
          (L.representative.map (stripParameter (s + ℓ), t)) < ε) ∧
      (∀ (s : ℝ) (t : ChordInterval), 1 ≤ s →
        dist (C.physicalMap (stripParameter s, t))
          (R.representative.map (stripParameter (s - ℓ), t)) < ε) := by
    have hWhole := hN₀ ℓ ((le_max_right _ _).trans hℓ) C hNorm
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
      (C₁ : Regional ℓ) (C₂ : Regional k)
      (hC₁ : ‖C₁.correction‖ ≤ bound ℓ) (hC₂ : ‖C₂.correction‖ ≤ bound k)
      (a : ℝ) (ha : 0 ≤ a)
      (hEq : C₁.physicalMap = compactStripShift a C₂.physicalMap) :
      |ℓ - k - a| < ηL ∧ |ℓ - k + a| < ηR := by
    obtain ⟨hCL, hCR⟩ := hOuter ℓ hℓ C₁ hC₁
    obtain ⟨hDL, hDR⟩ := hOuter k hk C₂ hC₂
    have hShift (s : ℝ) (t : ChordInterval) :
        C₁.physicalMap (stripParameter s, t) =
          C₂.physicalMap (stripParameter (s + a), t) := by
      rw [hEq, compactStripShift_finite]
    constructor
    · apply hDetectL (ℓ - k - a)
      intro s hs t
      have hFirst := hCL (s - k - a) t (by linarith [(abs_le.mp hs).2, hLengthL k hk])
      have hSecond := hDL (s - k) t (by linarith [(abs_le.mp hs).2, hLengthL k hk])
      have hTarget : s - k - a + ℓ = s + (ℓ - k - a) := by ring
      rw [hTarget] at hFirst
      rw [sub_add_cancel] at hSecond
      have hRead : C₁.physicalMap (stripParameter (s - k - a), t) =
          C₂.physicalMap (stripParameter (s - k), t) := by
        simpa only [sub_add_cancel] using hShift (s - k - a) t
      calc
        dist (L.representative.map (stripParameter (s + (ℓ - k - a)), t))
            (L.representative.map (stripParameter s, t)) ≤
          dist (L.representative.map (stripParameter (s + (ℓ - k - a)), t))
              (C₁.physicalMap (stripParameter (s - k - a), t)) +
            dist (C₁.physicalMap (stripParameter (s - k - a), t))
              (L.representative.map (stripParameter s, t)) := dist_triangle _ _ _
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
        dist (R.representative.map (stripParameter (s + (ℓ - k + a)), t))
            (R.representative.map (stripParameter s, t)) ≤
          dist (R.representative.map (stripParameter (s + (ℓ - k + a)), t))
              (C₂.physicalMap (stripParameter (s + ℓ + a), t)) +
            dist (C₂.physicalMap (stripParameter (s + ℓ + a), t))
              (R.representative.map (stripParameter s, t)) := dist_triangle _ _ _
        _ < ε + ε := add_lt_add (by simpa only [dist_comm] using hSecond)
          (by rw [← hRead]; exact hFirst)
        _ < dR := by linarith
  refine ⟨N, fun ℓ k hℓ hk C₁ C₂ hC₁ hC₂ a hEq ↦ ?_⟩
  by_cases ha : 0 ≤ a
  · exact hNonnegative ℓ k hℓ hk C₁ C₂ hC₁ hC₂ a ha hEq
  · have hInverse : C₂.physicalMap = compactStripShift (-a) C₁.physicalMap := by
      rw [hEq, ← compactStripShift_add, neg_add_cancel, compactStripShift_zero]
    have hBoth := hNonnegative k ℓ hk hℓ C₂ C₁ hC₂ hC₁ (-a)
      (neg_pos.mpr (lt_of_not_ge ha)).le hInverse
    have hLeft : k - ℓ - -a = -(ℓ - k - a) := by ring
    have hRight : k - ℓ + -a = -(ℓ - k + a) := by ring
    simpa only [hLeft, hRight, abs_neg] using hBoth

end JainFirst.Pairwise.TrineAmbient
