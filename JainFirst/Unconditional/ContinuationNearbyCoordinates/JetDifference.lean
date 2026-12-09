module

public import JainFirst.Native.StripAnalysis.DifferenceDecay
public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.Unconditional.ContinuationEndJets.Interfaces

/-!
# Actual same-end ambient differences at the retained weight

The common parametrized chord profiles cancel in the physical first jet.
Exact exterior agreement transfers the native end estimates to a preglue,
without asserting that the preglue solves the equation on its splice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- All derivatives of one actual ambient field approach its specified
parametrized end profile. The rate is a geometric rate, before weighting. -/
def AmbientTailJets (f endProfile : Point → A) (out : Bool) (rate : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
    ∀ z ∈ Floer.closedStrip, (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖iteratedFDerivWithin ℝ k (f - endProfile) Floer.closedStrip z‖ ≤
        C * Real.exp (-rate * |z.1|)

/-- Decreasing a decay rate preserves its actual physical estimates. -/
theorem AmbientTailJets.mono_rate {f e : Point → A} {out : Bool} {r r' : ℝ}
    (h : AmbientTailJets f e out r) (hr : r' ≤ r) :
    AmbientTailJets f e out r' := by
  intro k
  obtain ⟨C, R, hC, hR, hB⟩ := h k
  refine ⟨C, R, hC, hR, fun z hz hs ↦ (hB z hz hs).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  nlinarith [abs_nonneg z.1]

/-- The literal exterior formula transfers every derivative estimate.
Only the threshold changes, and no seam equation is assumed. -/
theorem AmbientTailJets.of_eventually_equal {f g e : Point → A} {out : Bool} {rate a : ℝ}
    (h : AmbientTailJets f e out rate)
    (hEq : ∀ z ∈ Floer.closedStrip,
      (if out then z.1 < -a else a < z.1) → g z = f z) :
    AmbientTailJets g e out rate := by
  intro k
  obtain ⟨C, R, hC, hR, hB⟩ := h k
  refine ⟨C, max R (|a| + 1), hC, hR.trans (le_max_left _ _), ?_⟩
  intro z hz hs
  have hTail : if out then z.1 ≤ -R else R ≤ z.1 := by
    cases out
    · exact (le_max_left _ _).trans hs
    · exact hs.trans (neg_le_neg (le_max_left _ _))
  have hStrict : if out then z.1 < -a else a < z.1 := by
    cases out
    · have hza := (le_max_right R (|a| + 1)).trans hs
      linarith [le_abs_self a]
    · have hza := hs.trans (neg_le_neg (le_max_right R (|a| + 1)))
      linarith [le_abs_self a]
  have hEv : g - e =ᶠ[𝓝[Floer.closedStrip] z] f - e := by
    cases out
    · filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds hStrict)]
        with y hy hya
      exact congrArg (fun v ↦ v - e y) (hEq y hy hya)
    · filter_upwards [self_mem_nhdsWithin,
        continuous_fst.continuousWithinAt.tendsto.eventually (Iio_mem_nhds hStrict)]
        with y hy hya
      exact congrArg (fun v ↦ v - e y) (hEq y hy hya)
  rw [hEv.iteratedFDerivWithin_eq (congrArg (fun v ↦ v - e z) (hEq z hz hStrict)) k]
  exact hB z hz hTail

/-- The actual weighted ambient first jet is integrable once the same
parametrized end profiles cancel at a rate above the original weight. -/
theorem memLp_difference_of_common_profile_jets
    (f g : Point → A) (ends : Bool → Point → A)
    (hf : ContDiffOn ℝ ∞ f Floer.closedStrip)
    (hg : ContDiffOn ℝ ∞ g Floer.closedStrip)
    (hends : ∀ out, ContDiffOn ℝ ∞ (ends out) Floer.closedStrip)
    {δ rate : ℝ} (hδ : δ < rate)
    (hfEnd : ∀ out, AmbientTailJets f (ends out) out rate)
    (hgEnd : ∀ out, AmbientTailJets g (ends out) out rate)
    (p : ℝ≥0∞) :
    MemLp (stripJet δ (f - g)) p μ := by
  obtain ⟨C, R, _, _, hB⟩ := exists_strip_firstJet_decay_of_jets (f - g) rate
    (exists_stripDifference_jet_decay f g ends hf hg hends rate hfEnd hgEnd)
  apply memLp_stripJet_of_exp_decay hδ (f - g) ((hf.sub hg).of_le (by simp))
    (C := C) (R := R) ?_ p
  intro z hz hR
  let L := fderivWithin ℝ (f - g) Floer.closedStrip z
  have hds : ‖L (1, 0)‖ ≤ ‖L‖ := by simpa [Prod.norm_def] using L.le_opNorm (1, 0)
  have hdt : ‖L (0, 1)‖ ≤ ‖L‖ := by simpa [Prod.norm_def] using L.le_opNorm (0, 1)
  have hv : ‖(f - g) z‖ ≤ ‖(f - g) z‖ + ‖L‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hL : ‖L‖ ≤ ‖(f - g) z‖ + ‖L‖ :=
    le_add_of_nonneg_left (norm_nonneg _)
  exact (max_le hv (max_le (hds.trans hL) (hdt.trans hL))).trans
    (by simpa only [neg_mul] using hB z hz hR)

section NativeContinuation

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} [FiniteDimensional ℝ A]
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval, M)}

/-- Read the published continuation end jets in a fixed smooth ambient
embedding, using one rate above the same retained weight on both ends. -/
theorem ambientTailJets_of_continuationFullEndJets
    (v : ContinuationStrip K lower upper input output) {δ : ℝ}
    (hv : ContinuationStripFullEndJets v δ)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) :
    ∃ rate > δ, ∀ out,
      AmbientTailJets (i ∘ stripMap v.map)
        (fun z : Point ↦ i ((if out then output else input) (chordParameter z.2))) out rate := by
  obtain ⟨rp, rn, _, _, hδp, hδn, hp, hn, _⟩ := hv
  refine ⟨min rp rn, lt_min hδp hδn, ?_⟩
  intro out
  cases out
  · apply AmbientTailJets.mono_rate (r := rp) _ (min_le_left _ _)
    intro k
    obtain ⟨C, R, hC, hR, hB⟩ := hp.1 i hi k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ hB z.1 z.2 hz hs⟩
  · apply AmbientTailJets.mono_rate (r := rn) _ (min_le_right _ _)
    intro k
    obtain ⟨C, R, hC, hR, hB⟩ := hn.1 i hi k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ hB z.1 z.2 hz hs⟩

end NativeContinuation

end JainFirst.Unconditional.ContinuationNearbyCoordinates
