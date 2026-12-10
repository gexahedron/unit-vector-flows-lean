module

public import JainFirst.Analysis.RegionalFiberDifferenceFirstJet
public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual ambient first-jet decay toward the matched chord

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The original chord-flow chart and original matched end jets give
value-and-full-derivative decay of the actual physical splice relative
to the complete time-dependent chord. The transverse chord derivative
is retained. All constants precede the neck length.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

local instance ambientFirstJetCoordinateProper : ProperSpace V :=
  FiniteDimensional.proper ℝ V

/-- The actual ambient discrepancy from the full matched chord. -/
def ambientChordError (i : M → A) (γ : C(ChordInterval, M))
    (m : C(Square, M)) (z : Point) : A :=
  i (stripMap m z) - i (γ (chordParameter z.2))

omit [IsManifold I ∞ M] [FiniteDimensional ℝ A] in
/-- Actual smooth maps and the full smooth chord give the local
differentiability needed for the physical difference and its derivative. -/
theorem ambientChordError_differentiableAt
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (m : C(Square, M))
    (hm : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap m) closedStrip)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ (γ ∘ chordParameter) Width)
    {z : Point} (hz : z ∈ openStrip) :
    DifferentiableAt ℝ (ambientChordError i γ m) z := by
  have hu : ContDiffOn ℝ ∞ (i ∘ stripMap m) closedStrip :=
    (i.contMDiff.comp_contMDiffOn hm).contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun q : Point ↦ i (γ (chordParameter q.2))) closedStrip :=
    ((i.contMDiff.comp_contMDiffOn hγ).contDiffOn).comp contDiff_snd.contDiffOn
      (fun _ hq ↦ hq)
  exact ((hu.sub hv).contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)

/-- Smooth chord-flow coordinates bound the physical value and full
first derivative by the corresponding coordinate first jet, locally.
The full chord profile, including its transverse derivative, is kept. -/
theorem exists_ambientChordError_firstJet_bound
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (C : ChordFlowCoordinates P L₀ L₁ γ V) :
    ∃ r > (0 : ℝ), closedBall (0 : V) r ⊆ C.chart.target ∧
      ∃ B > (0 : ℝ), ∀ (m : C(Square, M)) (ξ : Point → V) (z : Point),
        z ∈ openStrip → DifferentiableAt ℝ ξ z → ‖ξ z‖ ≤ r →
        (stripMap m =ᶠ[𝓝 z] fun q ↦ C.flow q.2 (C.chart.symm (ξ q))) →
        ‖ambientChordError i γ m z‖ + ‖fderiv ℝ (ambientChordError i γ m) z‖ ≤
          B * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) := by
  have hzero : (0 : V) ∈ C.chart.target := C.center_zero ▸ C.chart.map_source C.center_mem
  obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp C.chart.open_target 0 hzero
  have hQ : ContDiffOn ℝ ∞ (ambientChordTube i C) (univ ×ˢ ball (0 : V) ρ) :=
    (contDiffOn_ambientChordTube i C).mono (prod_mono subset_rfl hBall)
  obtain ⟨B, hB, hBound⟩ := exists_regional_fiberDifference_firstJet_bound
    (ambientChordTube i C) univ isOpen_univ hρ hQ Width isCompact_Icc (subset_univ _)
    (r := ρ / 2) (A := 1) (half_pos hρ).le (half_lt_self hρ) zero_le_one
  have hCentre (t : ℝ) (ht : t ∈ Width) :
      ambientChordTube i C (t, 0) = i (γ (chordParameter t)) := by
    have hψ : C.chart.symm (0 : V) = γ chordStart := by
      rw [← C.center_zero]
      exact C.chart.toPartialEquiv.left_inv C.center_mem
    have hpar : (chordParameter t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    change i (C.flow t (C.chart.symm 0)) = _
    rw [hψ, C.chord_eq (chordParameter t), hpar]
  refine ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hBall,
    B, hB, fun m ξ z hz hξ hsmall hmap ↦ ?_⟩
  have hSnd : HasFDerivAt (Prod.snd : Point → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hSndBound : ‖fderiv ℝ (Prod.snd : Point → ℝ) z‖ ≤ 1 := by
    rw [hSnd.fderiv]
    exact ContinuousLinearMap.norm_snd_le _ _ _
  have h := hBound Prod.snd ξ z hSnd.differentiableAt hξ
    (Ioo_subset_Icc_self hz) hsmall hSndBound
  have hEq : (fun q : Point ↦ ambientChordTube i C (q.2, ξ q) -
      ambientChordTube i C (q.2, 0)) =ᶠ[𝓝 z] ambientChordError i γ m := by
    filter_upwards [hmap, (isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with q hq hqStrip
    change ambientChordTube i C (q.2, ξ q) - ambientChordTube i C (q.2, 0) =
      i (stripMap m q) - i (γ (chordParameter q.2))
    rw [hCentre q.2 (Ioo_subset_Icc_self hqStrip), hq]
    rfl
  rw [hEq.eq_of_nhds, hEq.fderiv_eq] at h
  exact h

section Negative

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The literal negative preglue approaches the complete matched chord
in ambient value and full first derivative on its original splice window.
The inputs are the actual original coordinate end jets. -/
theorem exists_negative_ambientChordError_exp
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    {rate B : ℝ} (hrate : 0 < rate) (hB : 0 < B)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            B * Real.exp (-(rate * s)))
    (hw : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            B * Real.exp (rate * s)) :
    ∃ M₀ > (0 : ℝ), ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 + R / 2| ≤ 1 →
      ‖ambientChordError i x.val (negativeBreakingPreglue C w u R) z‖ +
        ‖fderiv ℝ (ambientChordError i x.val (negativeBreakingPreglue C w u R)) z‖ ≤
          M₀ * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨r, hr, _, D, hD, hphysical⟩ := exists_ambientChordError_firstJet_bound i C
  obtain ⟨B₀, hB₀, hjet⟩ := eventually_cutoffCoordinate_C1 C u.map w.map
    u.smooth w.smooth hrate hB hu hw
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ B₀ * Real.exp (-(rate * (R / 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul B₀
  refine ⟨D * B₀, mul_pos hD hB₀, ?_⟩
  filter_upwards [hhalf.eventually hjet, eventually_ge_atTop R₀,
    hexp.eventually (gt_mem_nhds hr)] with R hjetR hR hsmall
  intro z hz hwindow
  have hAt := hgood.at_length R hR
  have hsize : ‖negativeCoordinate C w u R z‖ +
      ‖fderiv ℝ (negativeCoordinate C w u R) z‖ ≤
        B₀ * Real.exp (-(rate * (R / 2))) := by
    have h := hjetR (z + (R / 2, 0))
      ⟨by simpa only [Prod.fst_add, mem_Icc] using abs_le.mp hwindow,
        by simpa only [Prod.snd_add, add_zero] using hz⟩
    have hD : fderiv ℝ (negativeCoordinate C w u R) z =
        fderiv ℝ (cutoffCoordinate C u.map w.map (R / 2)) (z + (R / 2, 0)) := by
      change fderiv ℝ (fun q : Point ↦
        cutoffCoordinate C u.map w.map (R / 2) (q + (R / 2, 0))) z = _
      exact fderiv_comp_add_right (R / 2, 0)
    rw [hD]
    exact h
  obtain ⟨hmap, htarget⟩ := negative_coordinate_germ C w u hAt hz hwindow
  have hξ := coordinate_differentiableAt_of_physical_germ C
    (negativeBreakingPreglue C w u R) hAt.smooth (negativeCoordinate C w u R) hz hmap htarget
  have hsmall' : ‖negativeCoordinate C w u R z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hsize).trans hsmall.le
  exact (hphysical _ _ z hz hξ hsmall' hmap).trans
    ((mul_le_mul_of_nonneg_left hsize hD.le).trans_eq (by ring))

end Negative

section Positive

variable {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- The positive physical splice has the same actual ambient first-jet
decay on its literal moving window. -/
theorem exists_positive_ambientChordError_exp
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    {rate B : ℝ} (hrate : 0 < rate) (hB : 0 < B)
    (hw : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            B * Real.exp (-(rate * s)))
    (hu : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            B * Real.exp (rate * s)) :
    ∃ M₀ > (0 : ℝ), ∀ᶠ R in atTop, ∀ z ∈ openStrip, |z.1 - R / 2| ≤ 1 →
      ‖ambientChordError i x.val (positiveBreakingPreglue C w u R) z‖ +
        ‖fderiv ℝ (ambientChordError i x.val (positiveBreakingPreglue C w u R)) z‖ ≤
          M₀ * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨r, hr, _, D, hD, hphysical⟩ := exists_ambientChordError_firstJet_bound i C
  obtain ⟨B₀, hB₀, hjet⟩ := eventually_cutoffCoordinate_C1 C w.map u.map
    w.smooth u.smooth hrate hB hw hu
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ B₀ * Real.exp (-(rate * (R / 2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul B₀
  refine ⟨D * B₀, mul_pos hD hB₀, ?_⟩
  filter_upwards [hhalf.eventually hjet, eventually_ge_atTop R₀,
    hexp.eventually (gt_mem_nhds hr)] with R hjetR hR hsmall
  intro z hz hwindow
  have hAt := hgood.at_length R hR
  have hsize : ‖positiveCoordinate C w u R z‖ +
      ‖fderiv ℝ (positiveCoordinate C w u R) z‖ ≤
        B₀ * Real.exp (-(rate * (R / 2))) := by
    have h := hjetR (z - (R / 2, 0))
      ⟨by simpa only [Prod.fst_sub, mem_Icc] using abs_le.mp hwindow,
        by simpa only [Prod.snd_sub, sub_zero] using hz⟩
    have hD : fderiv ℝ (positiveCoordinate C w u R) z =
        fderiv ℝ (cutoffCoordinate C w.map u.map (R / 2)) (z - (R / 2, 0)) := by
      change fderiv ℝ (fun q : Point ↦
        cutoffCoordinate C w.map u.map (R / 2) (q - (R / 2, 0))) z = _
      exact fderiv_comp_sub (R / 2, 0)
    rw [hD]
    exact h
  obtain ⟨hmap, htarget⟩ := positive_coordinate_germ C w u hAt hz hwindow
  have hξ := coordinate_differentiableAt_of_physical_germ C
    (positiveBreakingPreglue C w u R) hAt.smooth (positiveCoordinate C w u R) hz hmap htarget
  have hsmall' : ‖positiveCoordinate C w u R z‖ ≤ r :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hsize).trans hsmall.le
  exact (hphysical _ _ z hz hξ hsmall' hmap).trans
    ((mul_le_mul_of_nonneg_left hsize hD.le).trans_eq (by ring))

end Positive

end JainFirst.Unconditional.ContinuationPreglueResidual
