module

public import JainFirst.HamiltonianBoundaryFlowJets
public import JainFirst.StripBubbleChartJetBounds
public import JainFirst.ChordFlowConcentrationDensity
import all JainFirst.StripBubble3Boundary

/-! Read back the inverse Hamiltonian gauge directly on the same recorded
disc rescalings, including the actual boundary line. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

local notation "HP" => boundaryHalfPlane

/-- All input jets are those in the exact original bare boundary-affine
coordinates. Applying inverse flow at the actual physical time transports
them to the same disc gauge on the whole half-plane, without a subsequence. -/
theorem discCoreStraightenedJets_of_original
    (hω : form.IsSymplectic) {e : M → W} (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (u : ℕ → Strip D input output) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {v : ℂ → M} (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    (hVal : ∀ x ∈ HP,
      Tendsto (fun p : ℕ × ℂ ↦ (u p.1).complexMap (boundaryAffine upper s (ε p.1) p.2))
        (atTop ×ˢ 𝓝[HP] x) (𝓝 (v x)))
    (hJet : ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘
        (u n).complexMap ∘ boundaryAffine upper s (ε n)) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) HP)
      atTop (HP ∩ v ⁻¹' (extChartAt I q).source)) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (e ∘
        (chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s (ε n)) HP)
      (iteratedFDerivWithin ℝ k (e ∘ chordFlow D (if upper then 1 else 0) 0 ∘ v) HP)
      atTop HP := by
  let b : ℝ := if upper then 1 else 0
  let δ (n : ℕ) := if upper then -ε n else ε n
  let g (n : ℕ) := boundaryAffine upper s (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  let Ftime (q : ℝ × M) : M := chordFlow D q.1 0 q.2
  have hFtime : ContMDiff ((𝓘(ℝ)).prod I) I ∞ Ftime :=
    (chordFlow_contMDiff D hω.isNondegenerate).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    cases upper
    · simpa only [δ, Bool.false_eq_true, ite_false] using hε₀
    · simpa only [δ, ite_true, neg_zero] using hε₀.neg
  have him (n : ℕ) (z : ℂ) : (g n z).im = b + δ n * z.im := by
    cases upper <;> simp [g, b, δ, boundaryAffine, mul_im, sub_eq_add_neg]
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s : ℂ) + ((ε n : ℝ) : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s : ℂ) + Complex.I - ((ε n : ℝ) : ℂ) * z)
      fun_prop
  have hwin (x : ℂ) : ∀ᶠ n in atTop, MapsTo (g n) (HP ∩ ball x 1) complexStrip := by
    have ht : Tendsto (fun n ↦ ε n * (‖x‖ + 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hε₀.mul_const (‖x‖ + 2)
    filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn z hz
    refine boundaryAffine_mem_strip upper s (hε n).le hn.le
      ⟨hz.1, mem_closedBall_zero_iff.mpr ?_⟩
    have hb := norm_le_norm_add_norm_sub x z
    rw [← dist_eq_norm,dist_comm x z] at hb
    linarith only [hb,mem_ball.1 hz.2]
  have hsm (x : ℂ) (_hx : x ∈ HP) :
      ∃ r > 0, ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (w n) (HP ∩ ball x r) :=
    ⟨1,zero_lt_one,(hwin x).mono fun n hn ↦
      (u n).complexMap_smooth.comp (hg n).contMDiff.contMDiffOn hn⟩
  have hbd (q : M) (x : ℂ) (hx : x ∈ HP) (hq : v x ∈ (extChartAt I q).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ HP ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I q ∘ w n) HP z‖ ≤ B :=
    exists_local_chart_jets_of_convergence hx hv hq (hJet q)
  have hFlow := tendstoLocallyUniformlyOn_within_jets_timeMap Ftime hFtime hδ b
    hv hVal hsm hbd (η := e) isOpen_univ he'.contMDiff.contMDiffOn
  simp only [preimage_univ, inter_univ] at hFlow
  apply tendstoLocallyUniformlyOn_within_jets_congr_local Subset.rfl ?_ hFlow
  intro x _
  refine ⟨1,zero_lt_one,(hwin x).mono fun n hn z hz ↦ ?_⟩
  change e (chordFlow D (b + δ n * z.im) 0 ((u n).complexMap (g n z))) = _
  rw [← him]
  have hRead := congrArg (chordFlow D (g n z).im 0)
    (chordFlowStraightenedStrip_complexMap_recover hω (u n) (hn hz))
  rw [chordFlow_trans D hω.isNondegenerate, chordFlow_self] at hRead
  exact congrArg e hRead.symm

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreStraightenedJets_of_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreStraightenedJets_of_original
