module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsFixed
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.FixedJets
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Derivative

/-!
# First jets of smooth readouts of translated fixed features

The varying exterior alignment is a finite-dimensional parameter. Its exact
readout is smooth in that parameter, the width, and the original fixed-strip
features. The chain rule and uniform continuity on a compact jet carrier turn
the proved fixed-strip translation estimate into uniform convergence of the
full exterior feature jet. No convergence of a derivative of the alignment
with respect to neck length is needed or assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport (hasFDerivWithinAt_translate)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

section Readout

variable {Q X Y : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Derivative of the exact feature input `(alignment, width, feature)`.
The finite alignment is constant as a function of the strip point. -/
def readoutInputDerivative (L : Point →L[ℝ] X) : Point →L[ℝ] (Q × (ℝ × X)) :=
  ((0 : Point →L[ℝ] Q).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) +
    ((ContinuousLinearMap.inr ℝ Q (ℝ × X)).comp
      (ContinuousLinearMap.inr ℝ ℝ X)).comp L

theorem readoutInputDerivative_eq (L : Point →L[ℝ] X) :
    readoutInputDerivative (Q := Q) L =
      (0 : Point →L[ℝ] Q).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod L) := by
  ext z
  simp [readoutInputDerivative]

theorem continuous_readoutInputDerivative :
    Continuous (readoutInputDerivative (Q := Q) (X := X)) :=
  continuous_const.add (continuous_const.clm_comp continuous_id)

/-- Exact full first jet of a smooth readout of the translated fixed feature. -/
def readoutFirstJet (H : Q × (ℝ × X) → Y)
    (p : Q × (ℝ × (X × (Point →L[ℝ] X)))) : Y × (Point →L[ℝ] Y) :=
  (H (p.1, p.2.1, p.2.2.1),
    (fderiv ℝ H (p.1, p.2.1, p.2.2.1)).comp (readoutInputDerivative p.2.2.2))

theorem continuous_readoutFirstJet (H : Q × (ℝ × X) → Y) (hH : ContDiff ℝ ∞ H) :
    Continuous (readoutFirstJet H) := by
  have hb : Continuous (fun p : Q × (ℝ × (X × (Point →L[ℝ] X))) ↦
      (p.1, p.2.1, p.2.2.1)) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)
  exact (hH.continuous.comp hb).prodMk
    (((hH.continuous_fderiv (by simp)).comp hb).clm_comp
      (continuous_readoutInputDerivative.comp continuous_snd.snd.snd))

/-- The derivative in the readout jet is the literal derivative of the
translated slice. This holds on both physical boundary lines. -/
theorem readoutFirstJet_eq_slice (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    (H : Q × (ℝ × X) → Y) (hH : ContDiff ℝ ∞ H) (q : Q) (c : ℝ)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    readoutFirstJet H (q, z.2, featureJet f (z.1 + c, z.2)) =
      (H (q, z.2, stripMap f (z.1 + c, z.2)),
        fderivWithin ℝ (fun w : Point ↦ H (q, w.2, stripMap f (w.1 + c, w.2)))
          Floer.closedStrip z) := by
  have hz' : ((z.1 + c, z.2) : Point) ∈ Floer.closedStrip := hz
  have hd := hasFDerivWithinAt_translate c
    (((hf.differentiableOn (by simp)) (z.1 + c, z.2) hz'))
  have hInput := (hasFDerivAt_const z q).hasFDerivWithinAt.prodMk
    (hasFDerivAt_snd.hasFDerivWithinAt.prodMk hd)
  have hD := ((hH.differentiable (by simp))
    (q, z.2, stripMap f (z.1 + c, z.2))).hasFDerivAt.comp_hasFDerivWithinAt z hInput
  apply Prod.ext rfl
  rw [readoutFirstJet, readoutInputDerivative_eq]
  exact (hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz)).symm

/-- An exact exterior identity on an open region identifies the full actual
jet with the explicit smooth-readout jet, not merely its value. -/
theorem featureJet_eq_readoutFirstJet_of_eqOn
    (f : C(Square, X)) (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip)
    (g : C(Square, Y)) (H : Q × (ℝ × X) → Y) (hH : ContDiff ℝ ∞ H)
    (q : Q) (c : ℝ) {O : Set Point} (hO : IsOpen O)
    (heq : ∀ z ∈ Floer.closedStrip, z ∈ O →
      stripMap g z = H (q, z.2, stripMap f (z.1 + c, z.2)))
    {z : Point} (hz : z ∈ Floer.closedStrip) (hzO : z ∈ O) :
    featureJet g z = readoutFirstJet H (q, z.2, featureJet f (z.1 + c, z.2)) := by
  have hEq : stripMap g =ᶠ[𝓝[Floer.closedStrip] z]
      (fun w : Point ↦ H (q, w.2, stripMap f (w.1 + c, w.2))) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO)]
      with w hw hwO
    exact heq w hw hwO
  rw [readoutFirstJet_eq_slice f hf H hH q c hz]
  exact Prod.ext (heq z hz hzO) (hEq.fderivWithin_eq_of_mem hz)

end Readout

section Uniform

variable {A Q X Y : Type} [TopologicalSpace A]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An arbitrarily continuous shift parameter preserves uniform convergence
of a fixed feature jet with the previously proved translation estimate. -/
theorem tendstoUniformlyOn_translatedJet
    (J : Point → X × (Point →L[ℝ] X))
    (hJ : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖J (z + (r, 0)) - J z‖ ≤ ε)
    (c : A → ℝ) (hc : Continuous c) (a : A) :
    TendstoUniformlyOn (fun a' z ↦ J (z.1 + c a', z.2))
      (fun z ↦ J (z.1 + c a, z.2)) (𝓝 a) Floer.closedStrip := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨ρ, hρ, hsmall⟩ := hJ (ε / 2) (half_pos hε)
  have he := (hc.tendsto a).eventually (Metric.ball_mem_nhds (c a) hρ)
  filter_upwards [he] with a' ha' z hz
  have hdist : |c a' - c a| ≤ ρ := by
    rw [mem_ball, Real.dist_eq] at ha'
    exact ha'.le
  have h := hsmall (c a' - c a) hdist (z.1 + c a, z.2) hz
  have hshift : ((z.1 + c a, z.2) : Point) + (c a' - c a, 0) = (z.1 + c a', z.2) := by
    apply Prod.ext
    · dsimp
      ring
    · simp
  rw [hshift] at h
  rw [dist_eq_norm, norm_sub_rev]
  exact h.trans_lt (half_lt_self hε)

/-- The alignment and exact first jet enter a single uniformly continuous
readout on a compact neighbourhood of the fixed alignment. -/
theorem tendstoUniformlyOn_readoutFirstJet
    (H : Q × (ℝ × X) → Y) (hH : ContDiff ℝ ∞ H)
    (q : A → Q) (hq : Continuous q)
    (J : A → Point → X × (Point →L[ℝ] X)) {B : ℝ}
    (hB : ∀ a z, z ∈ Floer.closedStrip → ‖J a z‖ ≤ B)
    (a : A) (hJ : TendstoUniformlyOn J (J a) (𝓝 a) Floer.closedStrip) :
    TendstoUniformlyOn (fun a' z ↦ readoutFirstJet H (q a', z.2, J a' z))
      (fun z ↦ readoutFirstJet H (q a, z.2, J a z)) (𝓝 a) Floer.closedStrip := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  let K := closedBall (q a) 1 ×ˢ (Width ×ˢ closedBall (0 : X × (Point →L[ℝ] X)) B)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨η, hη, hsmall⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (continuous_readoutFirstJet H hH).continuousOn) ε hε
  have hq' := (hq.tendsto a).eventually
    (Metric.ball_mem_nhds (q a) (lt_min hη one_pos))
  filter_upwards [hq', Metric.tendstoUniformlyOn_iff.1 hJ η hη] with a' hq' hJ' z hz
  have hQa : (q a, z.2, J a z) ∈ K :=
    ⟨mem_closedBall_self zero_le_one, hz, by simpa using hB a z hz⟩
  have hQa' : (q a', z.2, J a' z) ∈ K :=
    ⟨(hq'.le.trans (min_le_right _ _)), hz, by simpa using hB a' z hz⟩
  apply hsmall _ hQa _ hQa'
  rw [Prod.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact max_lt (by rw [dist_comm]; exact hq'.trans_le (min_le_left _ _)) (hJ' z hz)

/-- Exterior jet convergence with the original translated fixed strip. -/
theorem tendstoUniformlyOn_readoutFirstJet_translated
    (H : Q × (ℝ × X) → Y) (hH : ContDiff ℝ ∞ H)
    (q : A → Q) (hq : Continuous q) (c : A → ℝ) (hc : Continuous c)
    (J : Point → X × (Point →L[ℝ] X)) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖J z‖ ≤ B)
    (hJ : ∀ ε > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      ‖J (z + (r, 0)) - J z‖ ≤ ε) (a : A) :
    TendstoUniformlyOn (fun a' z ↦ readoutFirstJet H (q a', z.2, J (z.1 + c a', z.2)))
      (fun z ↦ readoutFirstJet H (q a, z.2, J (z.1 + c a, z.2))) (𝓝 a) Floer.closedStrip :=
  tendstoUniformlyOn_readoutFirstJet H hH q hq
    (fun a' z ↦ J (z.1 + c a', z.2)) (fun _ z hz ↦ hB _ hz) a
    (tendstoUniformlyOn_translatedJet J hJ c hc a)

/-- The unshifted continuation exterior needs only its existing jet bound.
There is no translation-continuity premise on that fixed continuation strip. -/
theorem tendstoUniformlyOn_readoutFirstJet_fixed
    (H : Q × (ℝ × X) → Y) (hH : ContDiff ℝ ∞ H)
    (q : A → Q) (hq : Continuous q)
    (J : Point → X × (Point →L[ℝ] X)) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖J z‖ ≤ B) (a : A) :
    TendstoUniformlyOn (fun a' z ↦ readoutFirstJet H (q a', z.2, J z))
      (fun z ↦ readoutFirstJet H (q a, z.2, J z)) (𝓝 a) Floer.closedStrip := by
  apply tendstoUniformlyOn_readoutFirstJet H hH q hq (fun _ z ↦ J z) (fun _ ↦ hB) a
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  exact Eventually.of_forall fun _ _ _ ↦ by simpa using hε

end Uniform

end JainFirst.Unconditional.ContinuationEquationContinuity
