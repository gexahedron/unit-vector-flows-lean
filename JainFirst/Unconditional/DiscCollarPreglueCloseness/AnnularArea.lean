module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.AffineCapture
public import JainFirst.StripBubble4Area
public import JainFirst.ChordFlowConcentrationDensity
import all JainFirst.StripBubble3Boundary

/-! The area on the real insertion neck is the energy of the original
source strip on the corresponding complementary annulus. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Actual positive and negative oriented boundary insertions have the
same radial norm in the physical source. -/
theorem boundaryAffine_dist_same_node (upper : Bool) (s ε : ℝ) (z : ℂ) :
    dist (boundaryAffine upper s ε z) (boundaryAffine upper s 1 0) = |ε| * ‖z‖ := by
  rw [dist_eq_norm]
  cases upper
  · change ‖((s : ℂ) + ((ε : ℝ) : ℂ) * z) - ((s : ℂ) + (1 : ℂ) * 0)‖ = _
    rw [show ((s : ℂ) + ((ε : ℝ) : ℂ) * z) - ((s : ℂ) + (1 : ℂ) * 0) =
      ((ε : ℝ) : ℂ) * z by ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · change ‖((s : ℂ) + Complex.I - ((ε : ℝ) : ℂ) * z) -
        ((s : ℂ) + Complex.I - (1 : ℂ) * 0)‖ = _
    rw [show ((s : ℂ) + Complex.I - ((ε : ℝ) : ℂ) * z) -
        ((s : ℂ) + Complex.I - (1 : ℂ) * 0) = -(((ε : ℝ) : ℂ) * z) by ring,
      norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The area estimate is uniform over the actual physical annuli, while
the small disc footprint uses the same fixed normalized radius and the
same node and scale of the given convergence. -/
theorem annularAreaSmall_of_discMass
    (hω : form.IsSymplectic) (u : ℕ → Strip D input output)
    (upper : Bool) (s : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    {Q : ℝ} (hTotal : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 Q))
    (mass : ℕ → ℝ) (hExhaust : Tendsto mass atTop (𝓝 Q))
    (hMass : ∀ k : ℕ, Tendsto (fun n ↦ ∫ z in boundaryAffine upper s (ε n) ''
      (boundaryHalfPlane ∩ closedBall (0 : ℂ) ((k : ℝ) + 1)), (u n).complexDensity z)
      atTop (𝓝 (mass k))) :
    ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ a b : ℝ,
      2 * ε n * R ≤ a → b < 1 →
      let S : Set ℂ := {z | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
      (∫ z in S, boundaryAreaDensity form
        ((chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s 1)
        boundaryHalfPlane z) < η := by
  intro η hη
  have hDif : Tendsto (fun k ↦ Q - mass k) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub hExhaust :
      Tendsto (fun k ↦ Q - mass k) atTop (𝓝 (Q - Q)))
  obtain ⟨k,hk⟩ := (hDif.eventually_lt_const hη).exists
  let R : ℝ := (k : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let C (n : ℕ) := boundaryAffine upper s (ε n) ''
    (boundaryHalfPlane ∩ closedBall (0 : ℂ) R)
  have hc : ∀ n, IsCompact (C n) := by
    intro n
    have hCp : IsClosed boundaryHalfPlane := isClosed_le continuous_const Complex.continuous_im
    apply ((isCompact_closedBall (0 : ℂ) R).inter_left hCp).image
    cases upper
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + ((ε n : ℝ) : ℂ) * z)
      fun_prop
    · change Continuous (fun z : ℂ ↦ (s : ℂ) + Complex.I - ((ε n : ℝ) : ℂ) * z)
      fun_prop
  refine ⟨R,hR,?_⟩
  filter_upwards [(hTotal.sub (hMass k)).eventually_lt_const hk] with n hn a b ha hb
  let S : Set ℂ := {z | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b}
  have hSc : IsClosed S := (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  have hSub : S ⊆ boundaryHalfPlane ∩ closedBall 0 b :=
    fun z hz ↦ ⟨hz.1, mem_closedBall_zero_iff.2 hz.2.2⟩
  change (∫ z in S, _) < η
  have hAE := boundaryAffine_areaDensity_ae (chordFlowStraightenedStrip hω (u n))
    (fun _ _ ↦ rfl) upper s (ε := 1) (R := b) zero_lt_one (by simpa only [one_mul] using hb)
  rw [chordFlowStraightenedStrip_complexDensity hω (u n)] at hAE
  have hArea : (∫ z in S, boundaryAreaDensity form
      ((chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s 1)
      boundaryHalfPlane z) = ∫ z in boundaryAffine upper s 1 '' S, (u n).complexDensity z := by
    exact (integral_congr_ae (ae_mono (Measure.restrict_mono hSub le_rfl) hAE)).trans
      (integral_boundaryAffine_density upper s (ε := 1) zero_lt_one hSc.measurableSet (u n)).symm
  rw [hArea]
  have hDisj : boundaryAffine upper s 1 '' S ⊆ (C n)ᶜ := by
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
    have he := congrArg (fun q ↦ dist q (boundaryAffine upper s 1 0)) hxy
    rw [boundaryAffine_dist_same_node,boundaryAffine_dist_same_node,
      abs_of_pos (hε n),abs_one,one_mul] at he
    have hB := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy.2) (hε n).le
    have hPos := mul_pos (hε n) hR
    nlinarith only [he,hB,hPos,hx.2.1,ha]
  have hCompl := integral_add_compl (hc n).measurableSet (u n).integrable_complexDensity
  rw [(u n).integral_complexDensity] at hCompl
  have hCmp := setIntegral_mono_set (u n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u n).complexDensity_nonneg) (Eventually.of_forall hDisj)
  change (u n).energy - ∫ z in C n, (u n).complexDensity z < η at hn
  linarith only [hn,hCompl,hCmp]

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.boundaryAffine_dist_same_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.boundaryAffine_dist_same_node

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.annularAreaSmall_of_discMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.annularAreaSmall_of_discMass
