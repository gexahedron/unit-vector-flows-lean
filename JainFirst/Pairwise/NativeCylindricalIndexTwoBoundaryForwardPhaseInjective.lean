module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardPhaseSeparation
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhase
public import JainFirst.Analysis.ContinuousShiftRoot

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! No change in source planes or weights: the two **same** physical
moments first used in recovery also distinguish relative shifts of
forward representatives. Coarse localisation supplies the global part;
the already-proved unique scalar root supplies the local part. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxHeartbeats 3800000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}

/-- The two original real-length physical plateaux imply compact-open
convergence in the space in which the already chosen scalar probe is
continuous, even on compact test sets meeting the clamped time edges. -/
theorem cylindrical_forward_probeWindows_tendsto
    (u : Strip A middle output) (v : Strip A input middle) (w : ℝ → Strip A input output)
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (u.map (stripParameter (s+ℓ),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (v.map (stripParameter (s-ℓ),t)) < ε)) :
    Tendsto (fun ℓ ↦ reverseProbeWindow (-ℓ) (w ℓ).map) atTop (𝓝 (reverseProbeWindow 0 u.map)) ∧
    Tendsto (fun ℓ ↦ reverseProbeWindow ℓ (w ℓ).map) atTop (𝓝 (reverseProbeWindow 0 v.map)) := by
  constructor
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    obtain ⟨R,hR⟩ := (hK.image continuous_fst).bddAbove
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (R+1),hOuter ε hε] with ℓ hℓ h z hz
    have hzR : z.1 ≤ R := hR (mem_image_of_mem _ hz)
    have hZ : z.1-ℓ ≤ -1 := by linarith
    have h' := h.1 (z.1-ℓ) hZ (chordParameter z.2)
    rw [sub_add_cancel,dist_comm] at h'
    simp only [reverseProbeWindow,ContinuousMap.coe_mk,stripMap_compactStripShift,add_zero]
    simpa only [sub_eq_add_neg,stripMap,Strip.slice,ContinuousMap.curry_apply] using h'
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    obtain ⟨R,hR⟩ := (hK.image continuous_fst).bddBelow
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (1-R),hOuter ε hε] with ℓ hℓ h z hz
    have hzR : R ≤ z.1 := hR (mem_image_of_mem _ hz)
    have hZ : 1 ≤ z.1+ℓ := by linarith
    have h' := h.2 (z.1+ℓ) hZ (chordParameter z.2)
    rw [add_sub_cancel_right,dist_comm] at h'
    simp only [reverseProbeWindow,ContinuousMap.coe_mk,stripMap_compactStripShift,add_zero]
    simpa only [stripMap,Strip.slice,ContinuousMap.curry_apply] using h'

/-- The actual two normalized probe moments detect the two relative
physical core displacements between any two sufficiently long forward
representatives. Equality by translation thus forces both the length
and the translation to agree. No assumed global injectivity, Fredholm
hypothesis, or neck continuity enters this implication. -/
theorem cylindrical_forward_translate_eq_length_of_exact_probeMoments
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary) (hDistinct : input ≠ output)
    (w : ℝ → Strip A input output)
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (u.map (stripParameter (s+ℓ),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (v.map (stripParameter (s-ℓ),t)) < ε))
    (hCentral : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop, ∀ s, |s| ≤ 1 → ∀ t : ChordInterval,
      dist ((w ℓ).map (stripParameter s,t)) (middle.val t) < ε)
    (kL kR : Point × W → ℝ)
    (hContL : Continuous (uncurry (reverseProbePhase (i := i) kL)))
    (hContR : Continuous (uncurry (reverseProbePhase (i := i) kR)))
    (hDerivL : Continuous (fun p : ℝ × C(Point,M) ↦ deriv (fun s ↦ reverseProbePhase (i := i) kL s p.2) p.1))
    (hDerivR : Continuous (fun p : ℝ × C(Point,M) ↦ deriv (fun s ↦ reverseProbePhase (i := i) kR s p.2) p.1))
    (hRefL : reverseProbePhase (i := i) kL 0 (reverseProbeWindow 0 u.map) = 0)
    (hRefR : reverseProbePhase (i := i) kR 0 (reverseProbeWindow 0 v.map) = 0)
    (hSlopeL : HasDerivAt (fun s ↦ reverseProbePhase (i := i) kL s (reverseProbeWindow 0 u.map)) 1 0)
    (hSlopeR : HasDerivAt (fun s ↦ reverseProbePhase (i := i) kR s (reverseProbeWindow 0 v.map)) 1 0)
    (hPhase : ∀ᶠ ℓ in atTop,
      reverseProbePhase (i := i) kL 0 (reverseProbeWindow (-ℓ) (w ℓ).map) = 0 ∧
      reverseProbePhase (i := i) kR 0 (reverseProbeWindow ℓ (w ℓ).map) = 0) :
    ∃ L : ℝ, ∀ ℓ ≥ L, ∀ R ≥ L, ∀ a : ℝ,
      (∀ s t, (w ℓ).map (stripParameter s,t) = (w R).map (stripParameter (s+a),t)) →
      ℓ = R ∧ a = 0 := by
  obtain ⟨ηL,hηL,UL,hUL,hBaseL,qL,_,_,hUniqueL⟩ :=
    exists_continuous_unique_small_shift (reverseProbePhase (i := i) kL) hContL hDerivL hRefL
      (by rw [hSlopeL.deriv]; norm_num)
  obtain ⟨ηR,hηR,UR,hUR,hBaseR,qR,_,_,hUniqueR⟩ :=
    exists_continuous_unique_small_shift (reverseProbePhase (i := i) kR) hContR hDerivR hRefR
      (by rw [hSlopeR.deriv]; norm_num)
  obtain ⟨hLimL,hLimR⟩ := cylindrical_forward_probeWindows_tendsto u v w hOuter
  obtain ⟨L0,hL0⟩ := eventually_atTop.1
    ((hLimL.eventually (hUL.mem_nhds hBaseL)).and ((hLimR.eventually (hUR.mem_nhds hBaseR)).and hPhase))
  obtain ⟨L1,hL1⟩ := cylindrical_forward_translate_corresponding_centres_small u v hu hv hDistinct
    w hOuter hCentral (lt_min hηL hηR)
  refine ⟨max L0 L1,?_⟩
  intro ℓ hℓ R hR a hEq
  have h0₀ := hL0 ℓ ((le_max_left _ _).trans hℓ)
  have h0₁ := hL0 R ((le_max_left _ _).trans hR)
  obtain ⟨haL,haR⟩ := hL1 ℓ ((le_max_right _ _).trans hℓ) R ((le_max_right _ _).trans hR) a hEq
  have hShift : (w ℓ).map = compactStripShift a (w R).map := by
    apply compactStripMap_ext
    intro s t
    rw [compactStripShift_finite]
    exact hEq s t
  have hWin (s : ℝ) : reverseProbeWindow s (w ℓ).map = reverseProbeWindow (s+a) (w R).map := by
    rw [hShift]
    simp only [reverseProbeWindow,compactStripShift_add]
  let aL := a-ℓ+R
  let aR := a+ℓ-R
  have hLeft : reverseProbePhase (i := i) kL aL (reverseProbeWindow (-R) (w R).map) = 0 := by
    have h := h0₀.2.2.1
    rw [hWin,reverseProbePhase_window_add,zero_add] at h
    rw [reverseProbePhase_window_add,show aL+-R = -ℓ+a by dsimp [aL]; ring]
    exact h
  have hRight : reverseProbePhase (i := i) kR aR (reverseProbeWindow R (w R).map) = 0 := by
    have h := h0₀.2.2.2
    rw [hWin,reverseProbePhase_window_add,zero_add] at h
    rw [reverseProbePhase_window_add,show aR+R = ℓ+a by dsimp [aR]; ring]
    exact h
  have hZeroL : (0 : ℝ) ∈ Icc (-ηL) ηL := ⟨neg_nonpos.mpr hηL.le,hηL.le⟩
  have hZeroR : (0 : ℝ) ∈ Icc (-ηR) ηR := ⟨neg_nonpos.mpr hηR.le,hηR.le⟩
  have haL' : aL ∈ Icc (-ηL) ηL := abs_le.mp ((haL.trans_le (min_le_left _ _)).le)
  have haR' : aR ∈ Icc (-ηR) ηR := abs_le.mp ((haR.trans_le (min_le_right _ _)).le)
  have hUL' := (hUniqueL _ h0₁.1).2.2
  have hUR' := (hUniqueR _ h0₁.2.1).2.2
  have h₀ : aL = 0 := (hUL' aL haL' hLeft).trans (hUL' 0 hZeroL h0₁.2.2.1).symm
  have h₁ : aR = 0 := (hUR' aR haR' hRight).trans (hUR' 0 hZeroR h0₁.2.2.2).symm
  dsimp [aL] at h₀
  dsimp [aR] at h₁
  exact ⟨by linarith only [h₀,h₁],by linarith only [h₀,h₁]⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_probeWindows_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_probeWindows_tendsto

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_translate_eq_length_of_exact_probeMoments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_translate_eq_length_of_exact_probeMoments
