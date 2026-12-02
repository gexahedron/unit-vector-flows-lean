module

public import JainFirst.StripBubbleFlowJetTransport
public import JainFirst.HamiltonianBubbleTransport
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all JainFirst.StripBubble4HalfPlane
import all JainFirst.HigherConvergenceLocal
import all JainFirst.StripCompactnessRescaling

/-!
# Physical all-order jets after undoing Hamiltonian straightening

A jointly smooth time map transports local all-order bounds, including on the
closed half-plane edge. Convergence of the physical jets follows on the original
sequence from these bounds and convergence of values. No further subsequence is
selected, and convergence of physical derivatives is not an input.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A smooth varying time map preserves every actual within jet on the same
closed, convex, thick source sequence. The hypotheses are local bounds for the input family. -/
theorem tendstoLocallyUniformlyOn_within_jets_varyingTimeMap_on
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (hd : UniqueDiffOn ℝ S)
    (hthick : S ⊆ closure (interior S))
    (F : ℝ × M → M) (hF : ContMDiff ((𝓘(ℝ)).prod I) I ∞ F)
    {t ε : ℕ → ℝ} {b : ℝ} (ht : Tendsto t atTop (𝓝 b))
    (hε : Tendsto ε atTop (𝓝 0))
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
      (fun n ↦ iteratedFDerivWithin ℝ k
        (fun z : ℂ ↦ η (F (t n + ε n * z.im, u n z))) S)
      (iteratedFDerivWithin ℝ k (fun z : ℂ ↦ η (F (b, v z))) S)
      atTop (S ∩ (fun z : ℂ ↦ F (b, v z)) ⁻¹' V) := by
  let time (n : ℕ) (z : ℂ) := t n + ε n * z.im
  let U (n : ℕ) (z : ℂ) := F (time n z, u n z)
  let w (z : ℂ) := F (b, v z)
  have htime (n : ℕ) : ContDiff ℝ ∞ (time n) :=
    contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)
  have htimeJoint (x : ℂ) : Tendsto (fun p : ℕ × ℂ ↦ time p.1 p.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 b) := by
    have him := (continuous_im.continuousWithinAt : ContinuousWithinAt Complex.im S x).tendsto
    simpa only [time, zero_mul, add_zero, Function.comp_def] using
      (ht.comp tendsto_fst).add ((hε.comp tendsto_fst).mul (him.comp tendsto_snd))
  have hUJoint (x : ℂ) (hx : x ∈ S) : Tendsto (fun p : ℕ × ℂ ↦ U p.1 p.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (w x)) :=
    (hF.continuous.tendsto (b, v x)).comp ((htimeJoint x).prodMk_nhds (hval x hx))
  have hw : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w S :=
    hF.comp_contMDiffOn (contMDiffOn_const.prodMk hv)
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
        (fun z ↦ (time n z, u n z)) (S ∩ ball x (min R r)) :=
      (htime n).contMDiff.contMDiffOn.prodMk
        (hsn.mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))))
    exact contMDiffOn_iff_contDiffOn.1 (hη.comp (hF.comp_contMDiffOn harg)
      (fun z hz ↦ hnear hn (hrT ⟨ball_subset_ball (min_le_right _ _) hz.2, hz.1⟩)))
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
    obtain ⟨R, hR, hsu⟩ := hsm x hx.1
    obtain ⟨P, hP, T, hT, hnear⟩ := eventually_prod_iff.1
      ((hval x hx.1).eventually ((isOpen_extChartAt_source p).mem_nhds hxχ))
    obtain ⟨r, hr, hrT⟩ := Metric.mem_nhdsWithin_iff.1 hT
    let ρ := min R r
    have hρ : 0 < ρ := lt_min hR hr
    have hχwindow : ∀ᶠ n in atTop,
        MapsTo (u n) (S ∩ ball x ρ) χ.source ∧
        ContDiffOn ℝ ∞ (χ ∘ u n) (S ∩ ball x ρ) := by
      filter_upwards [hP, hsu] with n hn hsn
      have hm : MapsTo (u n) (S ∩ ball x ρ) χ.source :=
        fun z hz ↦ hnear hn (hrT ⟨ball_subset_ball (min_le_right _ _) hz.2, hz.1⟩)
      exact ⟨hm, contMDiffOn_iff_contDiffOn.1
        (hχ.comp (hsn.mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _)))) hm)⟩
    let pair (n : ℕ) (z : ℂ) : ℝ × E := (time n z, χ (u n z))
    have hpairsm : ∃ r > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (pair n) (S ∩ ball x r) :=
      ⟨ρ, hρ, hχwindow.mono fun n hn ↦ (htime n).contDiffOn.prodMk hn.2⟩
    have hpairlim : Tendsto (fun q : ℕ × ℂ ↦ pair q.1 q.2)
        (atTop ×ˢ 𝓝[S] x) (𝓝 (b, χ (v x))) :=
      (htimeJoint x).prodMk_nhds hχjoint
    have hpairbounds := exists_local_within_jets_prod hd
      (show ∃ r > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (time n) (S ∩ ball x r) from
        ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ (htime n).contDiffOn⟩)
      ⟨ρ, hρ, hχwindow.mono fun _ hn ↦ hn.2⟩
      (exists_local_within_jets_affine_time_of_tendsto hS hd ht hε x) (hbd p x hx.1 hxχ)
    let B : Set (ℝ × E) := univ ×ˢ χ.target
    let A (q : ℝ × E) : M := F (q.1, χ.symm q.2)
    have hB : IsOpen B := isOpen_univ.prod (isOpen_extChartAt_target p)
    have hA : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ A B := hF.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp
          contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)))
    let Tgt : Set (ℝ × E) := B ∩ A ⁻¹' V
    have hTgt : IsOpen Tgt := hA.continuousOn.isOpen_inter_preimage hB hV
    have hmem : (b, χ (v x)) ∈ Tgt := by
      refine ⟨⟨mem_univ _, χ.map_source hxχ⟩, ?_⟩
      change F (b, χ.symm (χ (v x))) ∈ V
      rw [χ.left_inv hxχ]
      exact hpatch x hx
    have hηA : ContDiffOn ℝ ∞ (η ∘ A) Tgt := contMDiffOn_iff_contDiffOn.1
      (hη.comp (hA.mono inter_subset_left) (fun _ hz ↦ hz.2))
    have hb := HigherConvergence.exists_local_jets_comp_target hd hTgt hmem hηA
      hpairsm hpairlim hpairbounds
    apply HigherConvergence.exists_local_jets_congr hρ _ hb
    exact hχwindow.mono fun n hn z hz ↦ by
      change η (F (time n z, χ.symm (χ (u n z)))) = η (F (time n z, u n z))
      rw [χ.left_inv (hn.1 hz)]
  have hj := HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
    hS hconv hd hthick hΩ hpoint hηsm hηbounds
  have hset : S ∩ Ω = S ∩ w ⁻¹' V := by
    simpa only [inter_comm] using hΩeq.symm
  rw [hset] at hj
  simpa only [U, w, time, Function.comp_def] using hj


/-- The specialization with fixed center time and a shrinking time slope. -/
theorem tendstoLocallyUniformlyOn_within_jets_timeMap_on
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (hd : UniqueDiffOn ℝ S)
    (hthick : S ⊆ closure (interior S))
    (F : ℝ × M → M) (hF : ContMDiff ((𝓘(ℝ)).prod I) I ∞ F)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (b : ℝ)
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
      (fun n ↦ iteratedFDerivWithin ℝ k
        (fun z : ℂ ↦ η (F (b + ε n * z.im, u n z))) S)
      (iteratedFDerivWithin ℝ k (fun z : ℂ ↦ η (F (b, v z))) S)
      atTop (S ∩ (fun z : ℂ ↦ F (b, v z)) ⁻¹' V) := by
  exact tendstoLocallyUniformlyOn_within_jets_varyingTimeMap_on
    hS hconv hd hthick F hF (t := fun _ ↦ b) (b := b) tendsto_const_nhds hε
    hv hval hsm hbd hV hη


/-- The closed upper half-plane specialization, with the original sequence and
all physical jets retained up to its boundary. -/
theorem tendstoLocallyUniformlyOn_within_jets_timeMap
    (F : ℝ × M → M) (hF : ContMDiff ((𝓘(ℝ)).prod I) I ∞ F)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (b : ℝ)
    {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v boundaryHalfPlane)
    (hval : ∀ x ∈ boundaryHalfPlane, Tendsto (fun p : ℕ × ℂ ↦ u p.1 p.2)
      (atTop ×ˢ 𝓝[boundaryHalfPlane] x) (𝓝 (v x)))
    (hsm : ∀ x ∈ boundaryHalfPlane, ∃ r > 0, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (boundaryHalfPlane ∩ ball x r))
    (hbd : ∀ p x, x ∈ boundaryHalfPlane → v x ∈ (extChartAt I p).source →
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
        ∀ z ∈ boundaryHalfPlane ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u n) boundaryHalfPlane z‖ ≤ B)
    {η : M → G} {V : Set M} (hV : IsOpen V) (hη : ContMDiffOn I 𝓘(ℝ, G) ∞ η V) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (fun z : ℂ ↦ η (F (b + ε n * z.im, u n z))) boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (fun z : ℂ ↦ η (F (b, v z))) boundaryHalfPlane)
      atTop (boundaryHalfPlane ∩ (fun z : ℂ ↦ F (b, v z)) ⁻¹' V) := by
  have hS : IsClosed boundaryHalfPlane := isClosed_le continuous_const continuous_im
  have hd : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
  have ht : boundaryHalfPlane ⊆ closure (interior boundaryHalfPlane) := by
    simpa only [boundaryHalfPlane, univ_inter] using
      subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
  exact tendstoLocallyUniformlyOn_within_jets_timeMap_on hS (convex_halfSpace_im_ge 0)
    hd ht F hF hε b hv hval hsm hbd hV hη

end JainFirst.StripCompactness
