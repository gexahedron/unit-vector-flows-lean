module

public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackMembership

/-!
# Completion in the original disc-face source

A smooth coordinate field with its actual original traces and first-jet
end decay belongs to the retained weighted source.  Its conformal state
is obtained by the original section's fixed-scale source equivalence;
no alternate tube, norm, map, or source radius is selected.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscSliceCoordinates

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace
open JainFirst.Native.StripAnalysis
open _root_.JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Square, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

omit [IsManifold I ∞ M] in
/-- A fixed-row smooth inverse is needed only on sufficiently late
tails.  Uniqueness in the unchanged tube identifies it with any
already constructed original coordinate field, including its actual
closed-strip first derivatives.  The late inverse radius and jet
constant are allowed to depend on this row. -/
theorem coordinate_firstJet_decay_of_compact_readback
    {Z D : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D] [CompleteSpace E]
    {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes) (q : C(Square, M))
    (ξ : Point → E)
    (hξBall : ∀ z ∈ closedStrip, ξ z ∈ ball (0 : E) S.radius)
    (hξTube : ∀ z ∈ closedStrip, S.tube (z, ξ z) = stripMap q z)
    {U K : Set Z} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ρ A₀ : ℝ} (hρ : 0 < ρ) (hA₀ : 0 ≤ A₀)
    (Q : Z × D → E) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : D) ρ))
    (χ : Point → Z) (d : Point → D)
    (hχ : ContDiffOn ℝ ∞ χ closedStrip) (hd : ContDiffOn ℝ ∞ d closedStrip)
    (hχK : MapsTo χ closedStrip K)
    (hDχ : ∀ z ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip z‖ ≤ A₀)
    (hZero : ∀ z ∈ closedStrip, Q (χ z, 0) = 0)
    (hRecover : ∀ z ∈ closedStrip, ‖d z‖ < ρ →
      Q (χ z, d z) ∈ ball (0 : E) S.radius ∧
      S.tube (z, Q (χ z, d z)) = stripMap q z)
    {rate C R : ℝ} (hRate : 0 < rate) (hC : 0 ≤ C)
    (hDecay : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖d z‖ + ‖fderivWithin ℝ d closedStrip z‖ ≤ C * Real.exp (-rate * |z.1|)) :
    ∃ B R' : ℝ, 0 ≤ B ∧ 0 ≤ R' ∧ ∀ z ∈ closedStrip, R' ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
        fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
          B * Real.exp (-(rate * |z.1|)) := by
  have hLimit : Tendsto (fun t : ℝ ↦ C * Real.exp (-rate * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hRate)).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hLimit.eventually (gt_mem_nhds (half_pos hρ)))
  let Ω : Set Point := {z | max N R < |z.1|}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have hSmall (z : Point) (hz : z ∈ closedStrip ∩ Ω) : ‖d z‖ ≤ ρ / 2 := by
    have hR : R ≤ |z.1| := ((le_max_right N R).trans_lt hz.2).le
    have hN' : N ≤ |z.1| := ((le_max_left N R).trans_lt hz.2).le
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hDecay z hz.1 hR)).trans
      (hN |z.1| hN').le
  obtain ⟨_, B, hB, hBound⟩ := exists_reverseExterior_readout_firstJetBound
    hU hK hKU hρ hA₀ Q hQ χ d hχ hd hχK hDχ hZero hΩ hSmall
  let reader : Point → E := fun z ↦ Q (χ z, d z)
  have hEq : EqOn ξ reader (closedStrip ∩ Ω) := by
    intro z hz
    obtain ⟨hBall, hTube⟩ := hRecover z hz.1
      ((hSmall z hz).trans_lt (half_lt_self hρ))
    exact S.tube_injective z (hξBall z hz.1) hBall
      ((hξTube z hz.1).trans hTube.symm)
  let R' := max (max N R + 1) 0
  refine ⟨B * C, R', mul_nonneg hB.le hC, le_max_right _ _, ?_⟩
  intro z hz hR'
  have hzΩ : z ∈ Ω := by
    change max N R < |z.1|
    have hCut : max N R + 1 ≤ R' := le_max_left _ _
    linarith only [hCut, hR']
  have hEqD : fderivWithin ℝ ξ closedStrip z =
      fderivWithin ℝ reader closedStrip z := by
    calc
      _ = fderivWithin ℝ ξ (closedStrip ∩ Ω) z :=
        (fderivWithin_inter (hΩ.mem_nhds hzΩ)).symm
      _ = fderivWithin ℝ reader (closedStrip ∩ Ω) z :=
        fderivWithin_congr' hEq ⟨hz, hzΩ⟩
      _ = _ := fderivWithin_inter (hΩ.mem_nhds hzΩ)
  have hJet : reverseReadbackJet ξ z = reverseReadbackJet reader z := by
    simp only [reverseReadbackJet, hEq ⟨hz, hzΩ⟩, hEqD]
  have hR : R ≤ |z.1| := ((le_max_right N R).trans_lt hzΩ).le
  have h := (hBound z ⟨hz, hzΩ⟩).trans
    (mul_le_mul_of_nonneg_left (hDecay z hz hR) hB.le)
  change ‖reverseReadbackJet ξ z‖ ≤ _
  rw [hJet]
  simpa only [reader, mul_assoc, neg_mul] using h

/-- Completion and full compactified-map recovery in the same measured
section.  Only the coordinate values are required to be small; no
smallness of the weighted source norm is used or asserted. -/
theorem exists_conformal_state_of_exp_decay
    (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
    (q : C(Square, M)) {rate C R r : ℝ}
    (hrate : δ < rate) (hr : 0 ≤ r) (hrQ : r < Q.native.tube.radius)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hplanes : ∀ s, ξ (s, 0) ∈ Q.native.chart.planes false s ∧
      ξ (s, 1) ∈ Q.native.chart.planes true s)
    (hsmall : ∀ z ∈ closedStrip, ‖ξ z‖ ≤ r)
    (hdec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
        fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
          C * Real.exp (-(rate * |z.1|)))
    (hTube : ∀ z ∈ closedStrip, Q.native.tube.tube (z, ξ z) = stripMap q z) :
    ∃ b : FaceConformalW1p side node ε δ Q.native.chart.planes,
      b ∈ Q.region ∧ Q.map b = q ∧
      (∀ z ∈ closedStrip, Q.readValue b z = ξ z) ∧
      ‖Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)‖ ≤ r := by
  obtain ⟨a, ha, hJet, hValue⟩ := Q.native.tube.exists_regional_state_of_exp_decay
    hrate hr hrQ ξ hξ hplanes hsmall hdec
  have hMap := Q.native.tube.map_eq_of_smooth_representative a ha ξ hξ hJet q hTube
  have hNorm : ‖Q.native.tube.fullBoundedValue a‖ ≤ r := by
    apply (BoundedContinuousFunction.norm_le hr).mpr
    intro z
    rw [Q.native.tube.fullBoundedValue_apply,
      Q.native.tube.value_smooth ξ a hξ hJet]
    exact hsmall _ (closedStripValuePoint z).property
  refine ⟨Q.sourceEquiv a, ?_, ?_, ?_, ?_⟩
  · change Q.sourceEquiv.symm (Q.sourceEquiv a) ∈ Q.native.chart.region
    rw [Q.sourceEquiv.symm_apply_apply, ← Q.native.region_eq]
    exact ha
  · change Q.native.chart.map (Q.sourceEquiv.symm (Q.sourceEquiv a)) = q
    rw [Q.sourceEquiv.symm_apply_apply, ← Q.native.map_eq]
    exact hMap
  · intro z hz
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (Q.sourceEquiv a)) z = ξ z
    rw [Q.sourceEquiv.symm_apply_apply]
    exact hValue z hz
  · simpa only [Q.sourceEquiv.symm_apply_apply] using hNorm

end JainFirst.Unconditional.DiscSliceCoordinates
