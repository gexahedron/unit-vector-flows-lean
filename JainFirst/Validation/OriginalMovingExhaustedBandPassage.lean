module

public import JainFirst.Validation.OriginalMovingExhaustedBadSliceMass
public import JainFirst.Validation.OriginalMovingQuarterBallMass
public import JainFirst.Unconditional.ContinuationEndWindowPassage.PaperInterface

/-!
# Unpunctured bounded-window passage on the same exhausted original band

PRIVATE SOURCE ONLY. Compiler and the literal Std3 guard are UNRUN.
Public pin: 987f220b4b91eb3f6b2aa2e629ee999781914e74.
The first two imports are exact private source-only predecessor roots.

The accepted endpoint packet is applied to the original varying native
source, the held F.seq and the supplied alleged-bad refinement nu.
No main-chain sequence, datum, frame, window, map or relative parameter
is chosen. The returned refinement belongs only to the auxiliary
bad-window compactness contradiction.

The exact band receipt hExact is the FULL exactEndpointLocus statement
for the same source and BOTH labels. It cannot be replaced by pointwise
Reading.agrees without checking the all-time quantifier. In the actual
three bands it is to be read from the original ExactOnStripData tails or
middle and the literal lower-track laws, not from a new data choice.

Local small energy is DERIVED from original exhaustion and the
quarter-ball inequality; it is not a new premise. No complete chord,
global energy identity, no-loss, matching or #377 result is claimed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Private.OriginalMovingExhaustedBandPassage

open JainFirst.Floer
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Private.OriginalMovingExhaustedBadSliceMass
  JainFirst.Private.OriginalMovingQuarterBallMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "R2" => ℝ × ℝ

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M}
  {input output : ℕ → C(ChordInterval, M)}

/-- On a genuinely exact designated autonomous band the original
exhaustion pays every local small-energy premise of the accepted
dependent endpoint passage, with the supplied empty puncture set. -/
theorem original_exhausted_exact_band_has_unpunctured_auxiliary_limit
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (input n) (output n))
    {J : Type} [Fintype J] {prescribed : J → ℕ → ℝ}
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
    (F : Extra prescribed Pred N)
    (hEx : Exhausts (mass u) F)
    {ν : ℕ → ℕ} (hν : StrictMono ν) {a : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun k ↦ |a k - F.all i (ν k)|) atTop atTop)
    {P : StripData form} {L₀ K : Set M} {ε : ℝ} (hε : 0 < ε)
    (hPassage : EscapingEndpointPassageAt P L₀ U K ε)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip →
      ∀ᶠ k in atTop, ∀ z ∈ Q,
        z.1 + a k ∈ exactEndpointLocus
          (D (F.seq (ν k))) P (low (F.seq (ν k))) (fun _ ↦ U) L₀ U) :
    ∃ (τ : ℕ → ℕ) (v : ℂ → M), StrictMono τ ∧
      NativeEscapingLimit P L₀ U K
        (fun n ↦ shiftedComplexMap (u (F.seq (ν (τ n)))) (a (τ n))) ∅ v := by
  let ub := fun k ↦ u (F.seq (ν k))
  have hConfb : ∀ k,
      MapsTo (stripMap (compactStripShift (a k) (ub k).map)) closedStrip K := by
    intro k q hq
    rw [stripMap_compactStripShift]
    exact hConf (F.seq (ν k)) (show (q.1+a k,q.2) ∈ closedStrip from hq)
  have hSmall : ∀ z ∈ realUnpunctured (∅ : Finset R2), ∃ r > 0,
      ∀ᶠ k in atTop,
        (∫ q in relativeBall z r,
          stripDensity P (compactStripShift (a k) (ub k).map) q) < ε := by
    intro z _hz
    let Q : Set R2 := closedBall z (1/4) ∩ closedStrip
    have hQ : IsCompact Q := (isCompact_closedBall _ _).inter_right
      (isClosed_Icc.preimage continuous_snd : IsClosed closedStrip)
    have hQS : Q ⊆ closedStrip := inter_subset_right
    have hBallS : relativeBall z (1/4) ⊆ closedStrip := inter_subset_right
    have hBallM : MeasurableSet (relativeBall z (1/4)) :=
      isOpen_ball.measurableSet.inter (isClosed_Icc.preimage continuous_snd).measurableSet
    have hMass := exhausted_original_mass_tendsto_zero_at_fixed_offset u F hEx hν ha z.1
    refine ⟨1/4,by norm_num,?_⟩
    filter_upwards [hExact Q hQ hQS, hMass.eventually (gt_mem_nhds hε)] with k hk hm
    have hAE :
        stripDensity P (compactStripShift (a k) (ub k).map) =ᵐ[
          volume.restrict (relativeBall z (1/4))]
        (fun q ↦ continuationDensity (D (F.seq (ν k)))
          (u (F.seq (ν k))).map (q + (a k,0))) := by
      filter_upwards [ae_restrict_mem hBallM,
        ae_restrict_of_ae (closedStrip_ae_le_openStrip hBallS)] with q hq hqo
      exact (u (F.seq (ν k))).compactStripShift_density_onEnd
        (exactEndpointLocus_coefficients (D (F.seq (ν k))) P
          (low (F.seq (ν k))) (fun _ ↦ U) L₀ U)
        (a k) q (hqo hq) (hk q ⟨ball_subset_closedBall hq.1,hq.2⟩)
    rw [integral_congr_ae hAE]
    exact (original_quarterBall_mass_le_shifted_native_footprint
      u (F.seq (ν k)) (a k) z).trans_lt hm
  obtain ⟨τ,v,hτ,hv⟩ := hPassage ub a ∅ hConfb hExact hSmall
  refine ⟨τ,v,hτ,?_⟩
  simpa only [ub] using hv

end JainFirst.Private.OriginalMovingExhaustedBandPassage

/-- info: 'JainFirst.Private.OriginalMovingExhaustedBandPassage.original_exhausted_exact_band_has_unpunctured_auxiliary_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingExhaustedBandPassage.original_exhausted_exact_band_has_unpunctured_auxiliary_limit
