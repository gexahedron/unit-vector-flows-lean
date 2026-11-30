module

public import JainFirst.Floer.MinimalDiscSimplicityScoped
import Mathlib.Topology.Sequences

/-!
# Transfer of simplicity from one full-area comparison disc

At minimal area, a conformal lift of a comparison disc must have dense image in the original
source. If the comparison disc is simple, compactness of its closed source then prevents any
extra preimage in the original disc, including a boundary preimage. This transfers the
project's dense-injective-point simplicity condition without assuming an omitted open patch.

Existence of a simple comparison disc remains an explicit geometric premise.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

omit [IsManifold I ∞ M] in
private theorem singleton_fiber_of_dense_lift (u v : Disc I L)
    {s : Set ℂ} {f : ℂ → ℂ} (hs : IsOpen s) (hsD : s ⊆ closedDisc)
    (hf : ContinuousOn f s) (hmap : MapsTo f s openDisc) (heq : EqOn (u ∘ f) v s)
    (hdense : closedDisc ⊆ closure (f '' s)) {z : ℂ} (hz : z ∈ s)
    (hsingle : ∀ w ∈ closedDisc, v w = v z → w = z)
    {w : ℂ} (hw : w ∈ closedDisc) (huw : u w = u (f z)) : w = f z := by
  obtain ⟨x, hx, hxlim⟩ := mem_closure_iff_seq_limit.1 (hdense hw)
  choose q hqs hqf using hx
  obtain ⟨a, ha, σ, hσ, hqlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (fun n ↦ hsD (hqs n))
  have hqD : Tendsto (q ∘ σ) atTop (𝓝[closedDisc] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hqlim, Eventually.of_forall fun n ↦ hsD (hqs (σ n))⟩
  have hvlim := (v.smooth.continuousOn a ha).tendsto.comp hqD
  have hxD : Tendsto (x ∘ σ) atTop (𝓝[closedDisc] w) :=
    tendsto_nhdsWithin_iff.2 ⟨hxlim.comp hσ.tendsto_atTop,
      Eventually.of_forall fun n ↦ by
        rw [Function.comp_apply, ← hqf (σ n)]
        exact ball_subset_closedBall (hmap (hqs (σ n)))⟩
  have hulim := (u.smooth.continuousOn w hw).tendsto.comp hxD
  have hvulim : Tendsto (fun n ↦ v (q (σ n))) atTop (𝓝 (u w)) := by
    convert hulim using 1
    funext n
    exact (heq (hqs (σ n))).symm.trans (congrArg u (hqf (σ n)))
  have hav : v a = v z := (tendsto_nhds_unique hvlim hvulim).trans
    (huw.trans (heq hz))
  have haz : a = z := hsingle a ha hav
  have hflim : Tendsto (fun n ↦ f (q (σ n))) atTop (𝓝 (f z)) :=
    (hf.continuousAt (hs.mem_nhds hz)).tendsto.comp (haz ▸ hqlim)
  have hxflim : Tendsto (fun n ↦ f (q (σ n))) atTop (𝓝 w) := by
    convert hxlim.comp hσ.tendsto_atTop using 1
    funext n
    exact hqf (σ n)
  exact (tendsto_nhds_unique hflim hxflim).symm

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- If a comparison disc has at least the original area, a conformal lift of almost all of
its source has dense image in the original closed disc. -/
theorem Disc.dense_image_of_conformal_lift_of_area_le (u v : Disc I L)
    (hu : u.IsHolomorphic J) (hnc : u.Nonconstant) (hJ : form.Tames J)
    {s : Set ℂ} {f : ℂ → ℂ} (hs : IsOpen s) (hsD : s ⊆ closedDisc)
    (hfull : volume (closedDisc \ s) = 0) (hf : DifferentiableOn ℂ f s) (hinj : InjOn f s)
    (hmap : MapsTo f s openDisc) (heq : EqOn (u ∘ f) v s)
    (harea : u.area form ≤ v.area form) : closedDisc ⊆ closure (f '' s) := by
  have hdense : openDisc ⊆ closure (f '' s) := by
    intro z hz
    by_contra hzcl
    let W := openDisc \ closure (f '' s)
    have hW : IsOpen W := isOpen_ball.sdiff isClosed_closure
    obtain ⟨w, hw, hd⟩ := hu.exists_regular_mem_open hnc hW sdiff_subset ⟨z, hz, hzcl⟩
    have hdisj : Disjoint (f '' s) W := disjoint_left.2 fun a ha hW ↦
      hW.2 (subset_closure ha)
    exact harea.not_gt (u.area_lt_of_conformal_lift v hu hJ hs hsD hfull hf hinj hmap heq
      hW sdiff_subset hdisj hw hd)
  have hcl := closure_minimal hdense isClosed_closure
  simpa only [openDisc, closure_ball (0 : ℂ) one_ne_zero] using hcl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A dense holomorphic lift of a simple comparison disc makes the original holomorphic
disc simple. Compactness rules out extra preimages on the whole closed source. -/
theorem Disc.simple_of_dense_conformal_lift (u v : Disc I L)
    (hu : u.IsHolomorphic J) (hv : v.Simple) {s : Set ℂ} {f : ℂ → ℂ}
    (hs : IsOpen s) (hsD : s ⊆ closedDisc) (hf : DifferentiableOn ℂ f s)
    (hmap : MapsTo f s openDisc) (heq : EqOn (u ∘ f) v s)
    (hdense : closedDisc ⊆ closure (f '' s)) : u.Simple := by
  have hsopen : s ⊆ openDisc := by
    simpa only [closedDisc, interior_closedBall _ one_ne_zero] using interior_maximal hsD hs
  intro z hz
  refine mem_closure_iff.2 fun W hW hzW ↦ ?_
  obtain ⟨_, haW, a, ha, rfl⟩ := mem_closure_iff.1 (hdense (ball_subset_closedBall hz))
    W hW hzW
  have hT : IsOpen (s ∩ f ⁻¹' W) := hf.continuousOn.isOpen_inter_preimage hs hW
  obtain ⟨b, hbT, hb⟩ := mem_closure_iff.1 (hv (hsopen ha)) _ hT ⟨ha, haW⟩
  have hfD := ((hf b hbT.1).differentiableAt (hs.mem_nhds hbT.1)).restrictScalars ℝ
  have huD := (u.smooth (f b) (ball_subset_closedBall (hmap hbT.1))).contMDiffAt
    (mem_of_superset (isOpen_ball.mem_nhds (hmap hbT.1)) ball_subset_closedBall)
  have hreg : Injective (mfderiv 𝓘(ℝ, ℂ) I u (f b)) := by
    apply (hu.injective_mfderiv_iff (hmap hbT.1)).2
    intro h0
    have hdu := (hu.mfderiv_eq_zero_iff (hmap hbT.1)).2 h0
    have hEq : (u ∘ f) =ᶠ[𝓝 b] v := eventuallyEq_of_mem (hs.mem_nhds hbT.1) heq
    have hEqD : (mfderiv 𝓘(ℝ, ℂ) I (u ∘ f) b : ℂ →L[ℝ] E) =
        mfderiv 𝓘(ℝ, ℂ) I v b := by
      ext q
      exact DFunLike.congr_fun (hEq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := I)) q
    have hdv : (mfderiv 𝓘(ℝ, ℂ) I v b : ℂ →L[ℝ] E) = 0 := by
      rw [← hEqD, mfderiv_comp b (huD.mdifferentiableAt (by simp))
        hfD.mdifferentiableAt, hdu, ContinuousLinearMap.zero_comp]
      rfl
    have hvinj : Injective (mfderiv 𝓘(ℝ, ℂ) I v b : ℂ →L[ℝ] E) := hb.2.1
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (hvinj (by rw [hdv]; rfl))
  refine ⟨f b, hbT.2, hmap hbT.1, hreg, ?_⟩
  intro w hw huw
  exact singleton_fiber_of_dense_lift u v hs hsD hf.continuousOn hmap heq hdense hbT.1
    hb.2.2 hw huw

/-- Minimal area and one simple comparison disc with a conformal lift imply simplicity.
Existence of the comparison disc and its lift is an explicit unresolved geometric premise;
no omitted-open-patch or separate sphere hypothesis is required for this implication. -/
theorem HolomorphicDisc.simple_of_minimal_area_of_simple_comparison
    (u : HolomorphicDisc I L J) (hJ : form.Tames J) {A : ℝ} (hA : 0 < A)
    (hdisc : ∀ v : HolomorphicDisc I L J, v.val.Nonconstant → A ≤ v.val.area form)
    (harea : u.val.area form = A)
    (hcomparison : ∃ (v : HolomorphicDisc I L J) (U : Set ℂ) (p : ℂ → ℂ),
      v.val.Nonconstant ∧ v.val.Simple ∧ IsOpen U ∧ U ⊆ openDisc ∧
      DifferentiableOn ℂ p U ∧ volume (closedDisc \ p '' U) = 0 ∧
      EqOn (v.val ∘ p) u.val U) : u.val.Simple := by
  obtain ⟨v, U, p, hv, hsimple, hU, hUD, hp, hcover, hfac⟩ := hcomparison
  have hnc : u.val.Nonconstant := by
    by_contra hnc
    exact hA.ne' (harea.symm.trans (u.val.area_eq_zero_of_not_nonconstant hnc))
  have hboundary : volume (closedDisc \ interior closedDisc) = 0 := by
    rw [closedDisc, interior_closedBall _ one_ne_zero, closedBall_sdiff_ball]
    exact volume.addHaar_sphere _ _
  obtain ⟨s, f, hs, hsD, hfull, hf, hinj, hfU, hright⟩ :=
    exists_conformal_section_ae_of_image_cover hU hp hboundary hcover
  have heq : EqOn (u.val ∘ f) v.val s := fun _ hy ↦
    (hfac (hfU hy)).symm.trans (congrArg (v.val : ℂ → M) (hright hy))
  have hmap : MapsTo f s openDisc := fun _ hy ↦ hUD (hfU hy)
  have hdense := u.val.dense_image_of_conformal_lift_of_area_le v.val u.property hnc hJ
    hs hsD hfull hf hinj hmap heq (harea.trans_le (hdisc v hv))
  exact u.val.simple_of_dense_conformal_lift v.val u.property hsimple hs hsD hf hmap heq hdense

variable {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {hform : form.IsNondegenerate} {j : N → M}

/-- The correctly scoped card follows from existence of one simple comparison disc with
almost-everywhere holomorphic coverage. This existence hypothesis is still open. -/
theorem minimalDiscSimplicityScoped_of_simple_comparisons
    [CompactSpace M] [FiniteDimensional ℝ F] [I'.Boundaryless]
    [CompactSpace N] [IsManifold I' ∞ N]
    (hL : hform.IsLagrangianEmbedding I' j)
    (hcomparisons : ∀ (J : SmoothAlmostComplexStructure I M), form.Compatible J →
      ∀ u : HolomorphicDisc I (range j) J, u.val.Nonconstant → ¬u.val.Simple →
        ∃ (v : HolomorphicDisc I (range j) J) (U : Set ℂ) (p : ℂ → ℂ),
          v.val.Nonconstant ∧ v.val.Simple ∧ IsOpen U ∧ U ⊆ openDisc ∧
          DifferentiableOn ℂ p U ∧ volume (closedDisc \ p '' U) = 0 ∧
          EqOn (v.val ∘ p) u.val U) : MinimalDiscSimplicityScoped hL := by
  apply (minimalDiscSimplicityScoped_iff_v1 hL).2
  intro J A hJ hA hdisc hsphere u harea
  by_contra hsimple
  have hnc : u.val.Nonconstant := by
    by_contra hnc
    exact hA.ne' (harea.symm.trans (u.val.area_eq_zero_of_not_nonconstant hnc))
  exact hsimple (u.simple_of_minimal_area_of_simple_comparison hJ.tames hA hdisc harea
    (hcomparisons J hJ u hnc hsimple))

/-- With every intended compact-pair instance retained, one simple comparison disc gives
the exact v1-style conclusion. Comparison-disc existence is an explicit open premise. -/
theorem minimalDiscSimplicity_v1_of_simple_comparisons
    [CompactSpace M] [FiniteDimensional ℝ F] [I'.Boundaryless]
    [CompactSpace N] [IsManifold I' ∞ N]
    (hL : hform.IsLagrangianEmbedding I' j)
    (hcomparisons : ∀ (J : SmoothAlmostComplexStructure I M), form.Compatible J →
      ∀ u : HolomorphicDisc I (range j) J, u.val.Nonconstant → ¬u.val.Simple →
        ∃ (v : HolomorphicDisc I (range j) J) (U : Set ℂ) (p : ℂ → ℂ),
          v.val.Nonconstant ∧ v.val.Simple ∧ IsOpen U ∧ U ⊆ openDisc ∧
          DifferentiableOn ℂ p U ∧ volume (closedDisc \ p '' U) = 0 ∧
          EqOn (v.val ∘ p) u.val U) : MinimalDiscSimplicity hL :=
  (minimalDiscSimplicityScoped_iff_v1 hL).1
    (minimalDiscSimplicityScoped_of_simple_comparisons hL hcomparisons)

end JainFirst.Floer
