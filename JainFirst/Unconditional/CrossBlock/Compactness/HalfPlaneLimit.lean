module

public import JainFirst.StripBubble4BoundaryJets
public import JainFirst.StripBubble4Regularity
public import JainFirst.StripBubble3Plane
public import JainFirst.StableExtraction3HalfPlaneLimit
public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
import all JainFirst.StripBubble3ManifoldJets
import all JainFirst.StableExtraction3Source
import all JainFirst.LagrangianBoundaryEnergy
import Mathlib.Analysis.Complex.Convex

import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Confined half-plane limits

Package P4 (first half) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copy of
`exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds` (`JainFirst/StripBubble4HalfPlane.lean`) for a
target which need not be compact and a Lagrangian label whose carrier need not be compact. The maps take their
values on the closed half-plane in a compact set `K`, and the label has closed range.

The base proof uses compactness of the target only for the compact set `range e` of Arzelà–Ascoli and for the
closedness of `range e` that puts the ambient limit back on the target; here both come from the compact set
`e '' K`, so the limit takes its values in `K`. It uses compactness of the label carrier only for the closedness of
`range j`, which is now a hypothesis.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Confined half-plane limit.** Copy of `exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds` for a
target which need not be compact and a label with closed range whose carrier need not be compact. The maps take
their values on the closed half-plane in a compact set `K`. Actual extraction on expanding half-plane windows: the
limit is smooth up to the edge, solves the limiting equation, has its edge on the label and its values in `K`; all
canonical jets and the full embedded first derivative converge up to the closed edge. -/
theorem exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds_confined
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
    {J : ℕ → ℂ → SmoothAlmostComplexStructure I M}
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : form.Tames J₀)
    (hA : ∀ n p, ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt I p).target))
    (hconv : ∀ p k, ∀ q ∈ univ ×ˢ (extChartAt I p).target,
      TendstoContDiffAt ℝ k (fun n (q : ℂ × E) ↦ (J n q.1).inChart p q.2)
        (fun q : ℂ × E ↦ J₀.inChart p q.2) atTop q)
    (hfixed : ∀ n z, z.im = 0 → J n z = J₀) {u : ℕ → ℂ → M}
    (huL : ∀ n z, z.im = 0 → u n z ∈ range j)
    (huK : ∀ n, ∀ z ∈ boundaryHalfPlane, u n z ∈ K)
    (hlocal : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u n) (boundaryHalfPlane ∩ ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ boundaryHalfPlane ∩ ball 0 ((m : ℝ) + 2),
        mfderivWithin 𝓘(ℝ, ℂ) I (u n) boundaryHalfPlane z Complex.I =
          J n z (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) boundaryHalfPlane z (1 : ℂ)) ∧
        ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : ℂ → M), StrictMono σ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v boundaryHalfPlane ∧
      (∀ z ∈ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) I v boundaryHalfPlane z Complex.I =
          J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v boundaryHalfPlane z (1 : ℂ))) ∧
      (∀ z, z.im = 0 → v z ∈ range j) ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (σ n)) (e ∘ v) atTop boundaryHalfPlane ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ u (σ n)) boundaryHalfPlane)
        (fderivWithin ℝ (e ∘ v) boundaryHalfPlane) atTop boundaryHalfPlane ∧
      (∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ u (σ n)) boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) boundaryHalfPlane) atTop
        (boundaryHalfPlane ∩ v ⁻¹' (extChartAt I p).source)) ∧
      ∀ z, v z ∈ K := by
  let HP := boundaryHalfPlane
  have hHP : IsClosed HP := isClosed_le continuous_const continuous_im
  have huniq : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hthick : HP ⊆ closure (interior HP) := by
    simpa only [HP, boundaryHalfPlane, univ_inter] using
      subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
  let U (m : ℕ) := ball (0 : ℂ) ((m : ℝ) + 2)
  let S (m : ℕ) := HP ∩ closedBall (0 : ℂ) ((m : ℝ) + 1)
  have hSU (m : ℕ) : S m ⊆ HP ∩ U m :=
    inter_subset_inter_right _ (closedBall_subset_ball (by linarith))
  have heK : IsCompact (e '' K) := hK.image he.continuous
  have hcompact : ∀ m : ℕ, ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ e ∘ u (n + N)) (HP ∩ closedBall 0 m) ∧
      ∀ x ∈ HP ∩ closedBall 0 m, ∃ Q, IsCompact Q ∧ ∀ n, (e ∘ u (n + N)) x ∈ Q := by
    intro m
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
    have hn (n : ℕ) := hN₀ (n + N₀) (Nat.le_add_left _ _)
    have hSd : UniqueDiffOn ℝ (S m) := by
      apply uniqueDiffOn_convex ((convex_halfSpace_im_ge 0).inter (convex_closedBall _ _))
      obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hthick (by simp [HP,
        boundaryHalfPlane] : (0 : ℂ) ∈ HP)) ((m : ℝ) + 1) (by positivity)
      refine ⟨y, ?_⟩
      rw [interior_inter, interior_closedBall _ (by positivity : (m : ℝ) + 1 ≠ 0)]
      exact ⟨hy, by simpa [dist_comm] using hxy⟩
    have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ u (n + N₀)) (HP ∩ U m) :=
      contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (hn n).1)
    have hb (n : ℕ) (z : ℂ) (hz : z ∈ S m) :
        ‖fderivWithin ℝ (e ∘ u (n + N₀)) (S m) z‖ ≤ C := by
      rw [fderivWithin_subset (hSU m) (hSd z hz)
        ((hf n).differentiableOn (by simp) z (hSU m hz)),
        fderivWithin_inter (isOpen_ball.mem_nhds (hSU m hz).2)]
      exact ((hn n).2 z (hSU m hz)).2
    have hequi := HigherConvergence.equicontinuousOn_of_compact_within_derivative_bounds
      (hHP.inter isClosed_closedBall)
      ((convex_halfSpace_im_ge 0).inter (convex_closedBall _ _))
      (fun n ↦ ((hf n).mono (hSU m)).differentiableOn (by simp))
      (fun K _ hKS ↦ ⟨C, fun n z hz ↦ hb n z (hKS hz)⟩)
    exact ⟨N₀, hequi.mono (fun z hz ↦ ⟨hz.1,
      mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.2).trans (by linarith))⟩),
      fun x hx ↦ ⟨e '' K, heK, fun n ↦ mem_image_of_mem e (huK (n + N₀) x hx.1)⟩⟩
  obtain ⟨φ, w, hφ, hw, hlim⟩ :=
    StableExtraction.exists_locallyUniformlyOn_subseq_of_exhausting_equicontinuity
      (f := fun n ↦ e ∘ u n) hHP hcompact
  have hwM : MapsTo w HP (e '' K) := fun z hz ↦
    heK.isClosed.mem_of_tendsto (hlim.tendsto_at hz)
      (Eventually.of_forall fun n ↦ mem_image_of_mem e (huK (φ n) z hz))
  let r (z : ℂ) : ℂ := (z.re : ℂ) + ((|z.im| : ℝ) : ℂ) * Complex.I
  have hr : Continuous r := (continuous_ofReal.comp continuous_re).add
    ((continuous_ofReal.comp continuous_im.abs).mul continuous_const)
  have hrHP : MapsTo r univ HP := fun z _ ↦ by
    simpa only [r, HP, boundaryHalfPlane, mem_ofPred_eq, add_im, ofReal_im, mul_im,
      ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add, add_zero] using abs_nonneg z.im
  have hrid : EqOn r id HP := fun z hz ↦ by
    change 0 ≤ z.im at hz
    apply Complex.ext <;> simp [r, abs_of_nonneg hz]
  have : Nonempty M := ⟨u 0 0⟩
  let v := invFun e ∘ w ∘ r
  have hev : e ∘ v = w ∘ r := funext fun z ↦ by
    obtain ⟨a, -, ha⟩ := hwM (hrHP (mem_univ z))
    exact invFun_eq ⟨a, ha⟩
  have hvK (z : ℂ) : v z ∈ K := by
    obtain ⟨a, haK, ha⟩ := hwM (hrHP (mem_univ z))
    change invFun e (w (r z)) ∈ K
    rw [← ha, leftInverse_invFun he.injective a]
    exact haK
  have hvc : Continuous v := by
    apply he.isInducing.continuous_iff.2
    rw [hev]
    exact continuousOn_univ.1 (hw.comp hr.continuousOn hrHP)
  have hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u (φ n)) (e ∘ v) atTop HP :=
    hlim.congr_right fun z hz ↦ by rw [hev, Function.comp_apply, hrid hz]; rfl
  have hvval (z : ℂ) (hz : z ∈ HP) : Tendsto (fun n ↦ u (φ n) z) atTop (𝓝 (v z)) :=
    he.isInducing.tendsto_nhds_iff.2 (hval.tendsto_at hz)
  have hjoint (z : ℂ) (hz : z ∈ HP) : Tendsto
      (fun q : ℕ × ℂ ↦ e (u (φ q.1) q.2)) (atTop ×ˢ 𝓝[HP] z) (𝓝 (e (v z))) :=
    HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hval
      ((he.continuous.comp hvc).continuousWithinAt)
  have hvL (z : ℂ) (hz : z.im = 0) : v z ∈ range j :=
    hC.mem_of_tendsto
      (hvval z hz.ge) (Eventually.of_forall fun n ↦ huL (φ n) z hz)
  have hdata (m : ℕ) : ∃ N₀ C, ∀ n,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u (φ (n + N₀))) (HP ∩ U m) ∧
      ∀ z ∈ HP ∩ U m,
        mfderivWithin 𝓘(ℝ, ℂ) I (u (φ (n + N₀))) HP z Complex.I =
          J (φ (n + N₀)) z (u (φ (n + N₀)) z)
            (mfderivWithin 𝓘(ℝ, ℂ) I (u (φ (n + N₀))) HP z (1 : ℂ)) ∧
        ‖fderivWithin ℝ (e ∘ u (φ (n + N₀))) HP z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hlocal m
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hC)
    exact ⟨N₀, C, fun n ↦ hN₀ _ (Nat.le_add_left _ _)⟩
  choose N₀ C hN₀ using hdata
  have hs (m : ℕ) : StrictMono (fun n : ℕ ↦ n + N₀ m) :=
    fun _ _ h ↦ Nat.add_lt_add_right h _
  have hO (p : M) : IsOpen (v ⁻¹' (extChartAt I p).source) :=
    (isOpen_extChartAt_source p).preimage hvc
  have hbounds (p : M) (x : ℂ) (hx : x ∈ HP ∩ v ⁻¹' (extChartAt I p).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ HP ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u (φ n)) HP z‖ ≤ B := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxU : x ∈ U m := mem_ball_zero_iff.2 (by linarith)
    have hc (k : ℕ) (q : ℂ × E) (hq : q ∈ univ ×ˢ (extChartAt I p).target) :
        TendstoContDiffAt ℝ k
          (fun n (q : ℂ × E) ↦ (J (φ (n + N₀ m)) q.1).inChart p q.2)
          (fun q : ℂ × E ↦ J₀.inChart p q.2) atTop q :=
      tendstoContDiffAt_iff.2 fun j hj ↦
        ((hconv p k q hq).tendsto_iteratedFDeriv hj).comp
          ((hφ.comp (hs m)).tendsto_atTop.prodMap tendsto_id)
    have hl : Tendsto (fun q : ℕ × ℂ ↦ e (u (φ (q.1 + N₀ m)) q.2))
        (atTop ×ˢ 𝓝[HP ∩ U m] x) (𝓝 (e (v x))) :=
      ((hjoint x hx.1).comp ((hs m).tendsto_atTop.prodMap tendsto_id)).mono_left
        (prod_mono le_rfl (nhdsWithin_mono _ inter_subset_left))
    have hA₀ : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ J₀.inChart p q.2)
        (univ ×ˢ (extChartAt I p).target) :=
      (J₀.contDiffOn_inChart p).comp contDiffOn_snd
        (fun _ (h : _ ∈ univ ×ˢ (extChartAt I p).target) ↦ h.2)
    have hb : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
        ∀ z ∈ HP ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (extChartAt I p ∘ u (φ (n + N₀ m))) HP z‖ ≤ B := by
      by_cases hx₀ : x.im = 0
      · obtain ⟨a, ha⟩ := hvL x hx₀
        apply HigherConvergence.exists_local_domain_halfPlane_jets_of_embedded_gradient
          (Jlim := fun _ : ℂ ↦ J₀)
          he he' hL hJ₀ isOpen_ball hxU hx₀ a p (ha.symm ▸ hx.2)
          (fun n ↦ (hN₀ m n).1) (fun n z hz ↦ ((hN₀ m n).2 z hz).1)
          (fun n z _ hz ↦ huL _ z hz) (fun n z _ hz ↦ hfixed _ z hz)
          (fun n ↦ hA _ p)
          hA₀ hc
          (fun K _ hKS ↦ ⟨C m, fun n z hz ↦ ((hN₀ m n).2 z (hKS hz)).2⟩)
        simpa only [ha] using hl
      · have hxi : 0 < x.im := lt_of_le_of_ne hx.1 (Ne.symm hx₀)
        let O := U m ∩ {z : ℂ | 0 < z.im}
        have hOi : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
        have hOs : O ⊆ HP ∩ U m := fun z hz ↦
          ⟨by change 0 ≤ z.im; exact hz.2.le, hz.1⟩
        have hPn (z : ℂ) (hz : z ∈ O) : HP ∈ 𝓝 z :=
          mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz.2)
            (fun _ h ↦ h.le)
        obtain ⟨r, hr, hb⟩ := HigherConvergence.exists_local_domain_jets_of_embedded_gradient
          he he' hOi ⟨hxU, hxi⟩ (fun n ↦ (hN₀ m n).1.mono hOs)
          (fun n z hz ↦ by
            simpa only [mfderivWithin_of_mem_nhds (hPn z hz)] using
              ((hN₀ m n).2 z (hOs hz)).1) p (v x) hx.2
          (fun n ↦ hA _ p)
          hA₀ hc
          (fun K _ hKO ↦ ⟨C m, fun n z hz ↦ by
            rw [← fderivWithin_of_mem_nhds (𝕜 := ℝ) (hPn z (hKO hz))]
            exact ((hN₀ m n).2 z (hOs (hKO hz))).2⟩)
          (by
            have hHPn := hPn x ⟨hxU, hxi⟩
            simpa only [nhdsWithin_eq_nhds.2 hHPn, Function.comp_def, Prod.map_fst,
              Prod.map_snd, id_eq] using
              (hjoint x hx.1).comp ((hs m).tendsto_atTop.prodMap tendsto_id))
        obtain ⟨s, hs, hsHP⟩ := Metric.isOpen_iff.1
          (isOpen_lt continuous_const continuous_im) x hxi
        refine ⟨min r s / 2, half_pos (lt_min hr hs), fun k ↦ ?_⟩
        obtain ⟨B, hB⟩ := hb k
        refine ⟨B, hB.mono fun n hn z hz ↦ ?_⟩
        have hzs : z ∈ {z : ℂ | 0 < z.im} := hsHP
          (closedBall_subset_ball ((half_lt_self (lt_min hr hs)).trans_le
            (min_le_right _ _)) hz.2)
        have hHPn : HP ∈ 𝓝 z := mem_of_superset
          ((isOpen_lt continuous_const continuous_im).mem_nhds hzs) (fun _ h ↦ h.le)
        rw [iteratedFDerivWithin_congr_set (Filter.eventuallyEqSet_univ.mpr hHPn) k,
          iteratedFDerivWithin_univ]
        exact hn z (closedBall_subset_closedBall
          ((half_le_self (lt_min hr hs).le).trans (min_le_left _ _)) hz.2)
    obtain ⟨r, hr, hb⟩ := hb
    refine ⟨r, hr, fun k ↦ ?_⟩
    obtain ⟨B, hB⟩ := hb k
    obtain ⟨L, hL⟩ := eventually_atTop.1 hB
    exact ⟨B, (eventually_ge_atTop (L + N₀ m)).mono fun n hn z hz ↦ by
      simpa only [Nat.sub_add_cancel (show N₀ m ≤ n by omega)] using
        hL (n - N₀ m) (by omega) z hz⟩
  have hsm (p : M) (x : ℂ) (hx : x ∈ HP ∩ v ⁻¹' (extChartAt I p).source) :
      ∃ r > 0, ∀ᶠ n in atTop,
        ContDiffOn ℝ ∞ (extChartAt I p ∘ u (φ n)) (HP ∩ ball x r) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hxU : x ∈ U m := mem_ball_zero_iff.2 (by linarith)
    have hvM := he.isInducing.tendsto_nhds_iff.2 (hjoint x hx.1)
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      (hvM.eventually ((isOpen_extChartAt_source (I := I) p).mem_nhds hx.2))
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhdsWithin_iff.1
      (hV.and (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxU)))
    obtain ⟨B, hB⟩ := hlocal m
    refine ⟨r, hr, ?_⟩
    filter_upwards [hP, hφ.tendsto_atTop.eventually hB] with n hn hnu
    have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I p) (extChartAt I p).source := by
      simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
    exact contMDiffOn_iff_contDiffOn.1 (hχ.comp
      (hnu.1.mono (fun z hz ↦ ⟨hz.1, (hrV ⟨hz.2, hz.1⟩).2⟩))
      (fun z hz ↦ hnear hn (hrV ⟨hz.2, hz.1⟩).1))
  have hpoint (p : M) (z : ℂ) (hz : z ∈ HP ∩ v ⁻¹' (extChartAt I p).source) :
      Tendsto (fun n ↦ extChartAt I p (u (φ n) z)) atTop
        (𝓝 (extChartAt I p (v z))) :=
    ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hz.2)).tendsto.comp (hvval z hz.1)
  have hreg (p : M) : ContDiffOn ℝ ∞ (extChartAt I p ∘ v)
      (HP ∩ v ⁻¹' (extChartAt I p).source) :=
    HigherConvergence.contDiffOn_of_local_within_jet_bounds hHP (convex_halfSpace_im_ge 0)
      huniq hthick (hO p) (hpoint p) (hsm p) (hbounds p)
  have hjets (p : M) (k : ℕ) :=
    HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      hHP (convex_halfSpace_im_ge 0) huniq hthick (hO p)
      (hpoint p) (hsm p) (hbounds p) k
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v HP := by
    intro x hx
    let p := v x
    let χ := extChartAt I p
    have hxχ : v x ∈ χ.source := mem_extChartAt_source p
    have hχsm := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp
      (contMDiffOn_iff_contDiffOn.2 (hreg p)) (fun z hz ↦ χ.map_source hz.2)
    have hlocal : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (HP ∩ v ⁻¹' χ.source) :=
      hχsm.congr (fun z hz ↦ (χ.left_inv hz.2).symm)
    exact (hlocal x ⟨hx, hxχ⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds ((hO p).mem_nhds hxχ)))
  have heh (x : ℂ) (hx : x ∈ HP) : ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
      ∀ z ∈ HP ∩ closedBall x r,
        ‖iteratedFDerivWithin ℝ k (e ∘ u (φ n)) HP z‖ ≤ B := by
    let p := v x
    let χ := extChartAt I p
    have hxχ : v x ∈ χ.source := mem_extChartAt_source p
    have hχe : ContDiffOn ℝ ∞ (e ∘ χ.symm) χ.target := contMDiffOn_iff_contDiffOn.1
      (he'.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hlimχ := ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds hxχ)).tendsto.comp
        (he.isInducing.tendsto_nhds_iff.2 (hjoint x hx))
    have hb := HigherConvergence.exists_local_jets_comp_target huniq
      (isOpen_extChartAt_target p) (χ.map_source hxχ) hχe (hsm p x ⟨hx, hxχ⟩)
      hlimχ (hbounds p x ⟨hx, hxχ⟩)
    obtain ⟨r, hr, hsw⟩ := hsm p x ⟨hx, hxχ⟩
    have hvM := he.isInducing.tendsto_nhds_iff.2 (hjoint x hx)
    obtain ⟨P, hP, V, hV, hnear⟩ := eventually_prod_iff.1
      (hvM.eventually ((isOpen_extChartAt_source (I := I) p).mem_nhds hxχ))
    obtain ⟨s, hs, hsV⟩ := Metric.mem_nhdsWithin_iff.1 hV
    apply HigherConvergence.exists_local_jets_congr hs _ hb
    exact hP.mono fun n hn z hz ↦ congrArg e (χ.left_inv (hnear hn (hsV ⟨hz.2, hz.1⟩)))
  have hepoint (z : ℂ) (hz : z ∈ HP ∩ univ) := hval.tendsto_at hz.1
  have hesm (x : ℂ) (hx : x ∈ HP ∩ univ) : ∃ r > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (e ∘ u (φ n)) (HP ∩ ball x r) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    obtain ⟨B, hB⟩ := hlocal m
    refine ⟨1, one_pos, (hφ.tendsto_atTop.eventually hB).mono fun n hn ↦ ?_⟩
    apply (contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn hn.1)).mono
    intro z hz
    exact ⟨hz.1, mem_ball_zero_iff.2 (by
      have h := norm_lt_of_mem_ball hz.2
      linarith)⟩
  have hejets (k : ℕ) :=
    HigherConvergence.tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds
      hHP (convex_halfSpace_im_ge 0) huniq hthick isOpen_univ hepoint hesm
      (fun x hx ↦ heh x hx.1) k
  have hder := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (fun z hz ↦ huniq z hz) (by simpa only [inter_univ] using hejets 1)
  refine ⟨φ, v, hφ, hv, ?_, hvL, hval, hder, hjets, hvK⟩
  intro z hz
  let p := v z
  let χ := extChartAt I p
  have hp : v z ∈ χ.source := mem_extChartAt_source p
  have hcder := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (fun z (hz : z ∈ HP ∩ v ⁻¹' χ.source) ↦ huniq z hz.1) (hjets p 1)
      |>.tendsto_at (show z ∈ HP ∩ v ⁻¹' χ.source from ⟨hz, hp⟩)
  have hcoeff := ((hconv p 0 (z, χ (v z)) ⟨mem_univ _, χ.map_source hp⟩).tendsto).comp
    (hφ.tendsto_atTop.prodMk (tendsto_const_nhds.prodMk_nhds (hpoint p z ⟨hz, hp⟩)))
  obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
  have hzU : z ∈ U m := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨B, hB⟩ := hlocal m
  have hceq : ∀ᶠ n in atTop,
      fderivWithin ℝ (χ ∘ u (φ n)) HP z Complex.I =
        (J (φ n) z).inChart p (χ (u (φ n) z))
          (fderivWithin ℝ (χ ∘ u (φ n)) HP z 1) := by
    filter_upwards [hφ.tendsto_atTop.eventually hB,
      (hvval z hz).eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with n hn hnp
    apply HigherConvergence.extChart_cauchyRiemann (huniq z hz) _ hnp (J (φ n) z)
      (hn.2 z ⟨hz, hzU⟩).1
    have hmd := (hn.1 z ⟨hz, hzU⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzU)))
    exact hmd.mdifferentiableWithinAt (by simp)
  have hC : Continuous (fun q : (E →L[ℝ] E) × (ℂ →L[ℝ] E) ↦ q.1 (q.2 1)) :=
    continuous_fst.clm_apply ((apply ℝ E (1 : ℂ)).continuous.comp continuous_snd)
  have heq := tendsto_nhds_unique_of_eventuallyEq
    (((apply ℝ E Complex.I).continuous.tendsto _).comp hcder)
    ((hC.tendsto _).comp (hcoeff.prodMk_nhds hcder)) hceq
  have hread := StableExtraction.fderivWithin_read_extChart (huniq z hz)
    (hv.mdifferentiableOn (by simp) z hz) hp
  change fderivWithin ℝ (χ ∘ v) HP z Complex.I = J₀.inChart p (χ (v z))
    (fderivWithin ℝ (χ ∘ v) HP z 1) at heq
  rw [hread Complex.I, hread 1, mfderiv_extChartAt_self, J₀.inChart_extChartAt_self] at heq
  exact heq

end JainFirst.Unconditional.CrossBlock.Confined
