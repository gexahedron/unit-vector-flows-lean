module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.TimeTransfer
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.Shell
import all JainFirst.StripBubble3Boundary

/-! The exact original Hamiltonian shell estimate also applies in the
literal homogeneous gauge. Its time component is uniformly small on
that physical shell; no separate jet bound in a different chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}

local notation "Ann" a:max b:max => {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b}

theorem discHomogeneousShellSmall_of_originalShell
    (hω : form.IsSymplectic) (u : ℕ → Strip D x x) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ}
    (hShell : let v (n : ℕ) := (u n).complexMap ∘ boundaryAffine upper s 1
      ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ r ∈ Icc (2 * ε n * R) b,
      ∀ a ∈ Ann (2 * ε n * R) b, r / 2 ≤ ‖a‖ → ‖a‖ ≤ r →
      ∀ c ∈ Ann (2 * ε n * R) b, r / 2 ≤ ‖c‖ → ‖c‖ ≤ r →
      dist (v n a) (v n c) < η) :
    let v (n : ℕ) := (chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s 1
    ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), b ≤ 1 / 2 ∧ ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ r ∈ Icc (2 * ε n * R) b,
      ∀ a ∈ Ann (2 * ε n * R) b, r / 2 ≤ ‖a‖ → ‖a‖ ≤ r →
      ∀ c ∈ Ann (2 * ε n * R) b, r / 2 ≤ ‖c‖ → ‖c‖ ≤ r →
      dist (v n a) (v n c) < η := by
  dsimp only
  intro η hη
  obtain ⟨δ,hδ,hFlow⟩ := actualBoundaryFlow_uniform (D := D) hω true η hη
  obtain ⟨b₀,hb₀,hb₀half,R,hR,hNative⟩ := hShell δ hδ
  let b := min b₀ (δ / 4)
  have hb : 0 < b := lt_min hb₀ (by positivity)
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  have hbhalf : b ≤ 1 / 2 := hbb₀.trans hb₀half
  have hbδ : b ≤ δ / 4 := min_le_right _ _
  refine ⟨b,hb,hbhalf,R,hR,hNative.mono fun n hn r hr a ha ha₁ ha₂ c hc hc₁ hc₂ ↦ ?_⟩
  let t (z : ℂ) := (boundaryAffine upper s 1 z).im
  have hmem {z : ℂ} (hz : z ∈ Ann (2 * ε n * R) b) : boundaryAffine upper s 1 z ∈ complexStrip :=
    boundaryAffine_mem_strip upper s (ε := 1) (R := b) zero_le_one
      (by rw [one_mul]; linarith only [hbhalf]) ⟨hz.1,mem_closedBall_zero_iff.2 hz.2.2⟩
  have hNativeClose := hn r ⟨hr.1,hr.2.trans hbb₀⟩
    a ⟨ha.1,ha.2.1,ha.2.2.trans hbb₀⟩ ha₁ ha₂
    c ⟨hc.1,hc.2.1,hc.2.2.trans hbb₀⟩ hc₁ hc₂
  have hTime : |t a - t c| < δ := by
    have H := actualBoundaryUnit_time_close upper s a c
    change |t a - t c| ≤ ‖a‖ + ‖c‖ at H
    linarith only [H,ha.2.2,hc.2.2,hbδ,hδ]
  have hRead (z : ℂ) (hz : z ∈ Ann (2 * ε n * R) b) :
      (chordFlowStraightenedStrip hω (u n)).complexMap (boundaryAffine upper s 1 z) =
        chordFlow D (t z) 0 ((u n).complexMap (boundaryAffine upper s 1 z)) := by
    have read := congrArg (chordFlow D (t z) 0)
      (chordFlowStraightenedStrip_complexMap_recover hω (u n) (hmem hz))
    change chordFlow D (t z) 0 (chordFlow D 0 (t z)
      ((chordFlowStraightenedStrip hω (u n)).complexMap (boundaryAffine upper s 1 z))) =
      chordFlow D (t z) 0 ((u n).complexMap (boundaryAffine upper s 1 z)) at read
    rw [chordFlow_trans D hω.isNondegenerate,chordFlow_self] at read
    exact read
  change dist ((chordFlowStraightenedStrip hω (u n)).complexMap (boundaryAffine upper s 1 a))
    ((chordFlowStraightenedStrip hω (u n)).complexMap (boundaryAffine upper s 1 c)) < η
  rw [hRead a ha,hRead c hc]
  exact hFlow (t a) (t c) (hmem ha) (hmem hc) _ _ hTime hNativeClose

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discHomogeneousShellSmall_of_originalShell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discHomogeneousShellSmall_of_originalShell
