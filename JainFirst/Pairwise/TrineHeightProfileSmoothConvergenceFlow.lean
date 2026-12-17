module

public import JainFirst.HamiltonianBoundaryFlowJets
public import JainFirst.StripBubbleChartJetBounds
import all JainFirst.HigherConvergenceLocal

/-!
# Smooth transport through the actual fixed strip-time flow

The strip-time coordinate remains fixed during profile extraction. Its
derivatives are bounded on every compact source window. Pairing these
bounds with the straightened chart jets and applying the jointly smooth
Hamiltonian flow gives all physical chart jets on the same sequence.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A fixed smooth source-time function and a jointly smooth target flow
preserve all closed-source chart jets. The source sequence is unchanged.
Only value convergence and local input jet bounds are assumed. -/
theorem trineProfile_tendstoLocallyUniformlyOn_jets_fixedTimeMap
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (hd : UniqueDiffOn ℝ S)
    (hthick : S ⊆ closure (interior S))
    (time : ℂ → ℝ) (htime : ContDiff ℝ ∞ time)
    (F : ℝ × M → M) (hF : ContMDiff ((𝓘(ℝ)).prod I) I ∞ F)
    {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v S)
    (hval : ∀ x ∈ S, Tendsto (fun p : ℕ × ℂ ↦ u p.1 p.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (v x)))
    (hsm : ∀ x ∈ S, ∃ r > 0, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (S ∩ ball x r))
    (hbd : ∀ p x, x ∈ S → v x ∈ (extChartAt I p).source →
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
        ∀ z ∈ S ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) S z‖ ≤ B)
    {η : M → G} {V : Set M} (hV : IsOpen V) (hη : ContMDiffOn I 𝓘(ℝ, G) ∞ η V) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (fun z : ℂ ↦ η (F (time z, u n z))) S)
      (iteratedFDerivWithin ℝ k (fun z : ℂ ↦ η (F (time z, v z))) S)
      atTop (S ∩ (fun z : ℂ ↦ F (time z, v z)) ⁻¹' V) := by
  let U (n : ℕ) (z : ℂ) := F (time z, u n z)
  let w (z : ℂ) := F (time z, v z)
  have htimeJoint (x : ℂ) : Tendsto (fun p : ℕ × ℂ ↦ time p.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (time x)) :=
    htime.continuous.continuousWithinAt.tendsto.comp tendsto_snd
  have hUJoint (x : ℂ) (hx : x ∈ S) : Tendsto (fun p : ℕ × ℂ ↦ U p.1 p.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (w x)) :=
    (hF.continuous.tendsto (time x, v x)).comp ((htimeJoint x).prodMk_nhds (hval x hx))
  have hw : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w S :=
    hF.comp_contMDiffOn (htime.contMDiff.contMDiffOn.prodMk hv)
  obtain ⟨Ω, hΩ, hΩeq⟩ := (_root_.continuousOn_iff'.1 hw.continuousOn) V hV
  have hpatch (x : ℂ) (hx : x ∈ S ∩ Ω) : w x ∈ V := by
    have h : x ∈ Ω ∩ S := ⟨hx.2, hx.1⟩
    rw [← hΩeq] at h
    exact h.1
  have hpoint (x : ℂ) (hx : x ∈ S ∩ Ω) :
      Tendsto (fun n ↦ η (U n x)) atTop (𝓝 (η (w x))) :=
    (hη.continuousOn.continuousAt (hV.mem_nhds (hpatch x hx))).tendsto.comp
      ((hUJoint x hx.1).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hx.1)))
  have hηsm (x : ℂ) (hx : x ∈ S ∩ Ω) : ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (η ∘ U n) (S ∩ ball x r) := by
    obtain ⟨R, hR, hsu⟩ := hsm x hx.1
    obtain ⟨P, hP, T, hT, hnear⟩ := eventually_prod_iff.1
      ((hUJoint x hx.1).eventually (hV.mem_nhds (hpatch x hx)))
    obtain ⟨r, hr, hrT⟩ := Metric.mem_nhdsWithin_iff.1 hT
    refine ⟨min R r, lt_min hR hr, ?_⟩
    filter_upwards [hP, hsu] with n hn hsn
    have harg : ContMDiffOn 𝓘(ℝ, ℂ) ((𝓘(ℝ)).prod I) ∞
        (fun z ↦ (time z, u n z)) (S ∩ ball x (min R r)) :=
      htime.contMDiff.contMDiffOn.prodMk
        (hsn.mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))))
    exact contMDiffOn_iff_contDiffOn.1 (hη.comp (hF.comp_contMDiffOn harg)
      (fun z hz ↦ hnear hn (hrT ⟨ball_subset_ball (min_le_right _ _) hz.2, hz.1⟩)))
  have hTimeBounds (x : ℂ) : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ _n : ℕ in atTop,
      ∀ z ∈ S ∩ closedBall x r, ‖iteratedFDerivWithin ℝ k time S z‖ ≤ B := by
    refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    have hK : IsCompact (S ∩ closedBall x 1) := (isCompact_closedBall x 1).of_isClosed_subset
      (hS.inter isClosed_closedBall) inter_subset_right
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((htime.contDiffOn.continuousOn_iteratedFDerivWithin (by simp) hd).mono inter_subset_left)
    exact ⟨B, Eventually.of_forall fun _n z hz ↦ hB z hz⟩
  have hηbounds (x : ℂ) (hx : x ∈ S ∩ Ω) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ S ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (η ∘ U n) S z‖ ≤ B := by
    let p := v x
    let χ := extChartAt I p
    have hxχ : v x ∈ χ.source := mem_extChartAt_source p
    have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
      simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
    have hχjoint : Tendsto (fun q : ℕ × ℂ ↦ χ (u q.1 q.2))
        (atTop ×ˢ 𝓝[S] x) (𝓝 (χ (v x))) :=
      (hχ.continuousOn.continuousAt ((isOpen_extChartAt_source p).mem_nhds hxχ)).tendsto.comp
        (hval x hx.1)
    obtain ⟨ρ, hρ, hχwindow⟩ := exists_eventual_local_smooth_chart_window
      hxχ (hsm x hx.1) (hval x hx.1)
    let pair (n : ℕ) (z : ℂ) : ℝ × E := (time z, χ (u n z))
    have hpairsm : ∃ r > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (pair n) (S ∩ ball x r) :=
      ⟨ρ, hρ, hχwindow.mono fun n hn ↦ htime.contDiffOn.prodMk hn.2⟩
    have hpairlim : Tendsto (fun q : ℕ × ℂ ↦ pair q.1 q.2)
        (atTop ×ˢ 𝓝[S] x) (𝓝 (time x, χ (v x))) :=
      (htimeJoint x).prodMk_nhds hχjoint
    have hpairbounds := exists_local_within_jets_prod hd
      (show ∃ r > 0, ∀ᶠ _n : ℕ in atTop, ContDiffOn ℝ ∞ time (S ∩ ball x r) from
        ⟨1, zero_lt_one, Eventually.of_forall fun _ ↦ htime.contDiffOn⟩)
      ⟨ρ, hρ, hχwindow.mono fun _ hn ↦ hn.2⟩ (hTimeBounds x) (hbd p x hx.1 hxχ)
    let B : Set (ℝ × E) := univ ×ˢ χ.target
    let A (q : ℝ × E) : M := F (q.1, χ.symm q.2)
    have hB : IsOpen B := isOpen_univ.prod (isOpen_extChartAt_target p)
    have hA : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ A B := hF.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp
          contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)))
    let Tgt : Set (ℝ × E) := B ∩ A ⁻¹' V
    have hTgt : IsOpen Tgt := hA.continuousOn.isOpen_inter_preimage hB hV
    have hmem : (time x, χ (v x)) ∈ Tgt := by
      refine ⟨⟨mem_univ _, χ.map_source hxχ⟩, ?_⟩
      change F (time x, χ.symm (χ (v x))) ∈ V
      rw [χ.left_inv hxχ]
      exact hpatch x hx
    have hηA : ContDiffOn ℝ ∞ (η ∘ A) Tgt := contMDiffOn_iff_contDiffOn.1
      (hη.comp (hA.mono inter_subset_left) (fun _ hz ↦ hz.2))
    have hb := HigherConvergence.exists_local_jets_comp_target hd hTgt hmem hηA
      hpairsm hpairlim hpairbounds
    apply HigherConvergence.exists_local_jets_congr hρ _ hb
    exact hχwindow.mono fun n hn z hz ↦ by
      change η (F (time z, χ.symm (χ (u n z)))) = η (F (time z, u n z))
      rw [χ.left_inv (hn.1 hz)]
  have hj := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    hS hconv hd hthick hΩ hpoint hηsm hηbounds
  have hset : S ∩ Ω = S ∩ w ⁻¹' V := by
    simpa only [inter_comm] using hΩeq.symm
  rw [hset] at hj
  simpa only [U, w, Function.comp_def] using hj

end JainFirst.Pairwise.TrineAmbient
