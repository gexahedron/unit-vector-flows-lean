module

public import JainFirst.PaperFaithful.Pearl2.TrineDiagonalContactPersistence
public import JainFirst.Floer.SpatialJetOperations
public import JainFirst.Floer.Disc
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Persistence of the positive source boundary phase

A family of closed-disc maps approaching the axial coordinate in all jets
has exactly one positive real boundary crossing nearby. The proof uses the
actual right-circle graph; the negative ray cannot contribute a spurious
solution when passing from a local zero to the entire boundary circle.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private def positivePhaseArc (t : ℝ) : ℂ :=
  (Real.sqrt (1 - t ^ 2) : ℂ) + (t : ℂ) * Complex.I

@[simp] private theorem positivePhaseArc_re (t : ℝ) :
    (positivePhaseArc t).re = Real.sqrt (1 - t ^ 2) := by
  simp [positivePhaseArc, Complex.mul_re]

@[simp] private theorem positivePhaseArc_im (t : ℝ) : (positivePhaseArc t).im = t := by
  simp [positivePhaseArc, Complex.mul_im]

private theorem positivePhaseArc_mem_discBoundary {t : ℝ} (ht : |t| ≤ 1) :
    positivePhaseArc t ∈ discBoundary := by
  have ht2 : t ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  apply mem_sphere_zero_iff_norm.2
  have hh : ‖positivePhaseArc t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, positivePhaseArc_re, positivePhaseArc_im,
      ← sq, Real.sq_sqrt (sub_nonneg.2 ht2)]
    ring
  nlinarith [norm_nonneg (positivePhaseArc t)]

private theorem positivePhaseArc_im_eq {z : ℂ} (hz : z ∈ discBoundary) (hr : 0 < z.re) :
    positivePhaseArc z.im = z := by
  apply Complex.ext
  · rw [positivePhaseArc_re]
    have hn := mem_sphere_zero_iff_norm.1 hz
    rw [show 1 - z.im ^ 2 = z.re ^ 2 by
      simpa only [hn, one_pow] using Complex.sq_norm_sub_sq_im z, Real.sqrt_sq hr.le]
  · exact positivePhaseArc_im _

private theorem positivePhaseArc_contDiffAt {t : ℝ} (ht : |t| < 1) :
    ContDiffAt ℝ ∞ positivePhaseArc t := by
  have ht2 : t ^ 2 < 1 := by
    simpa only [sq_abs, one_pow] using pow_lt_pow_left₀ ht (abs_nonneg t) (by norm_num : 2 ≠ 0)
  have hc : ContDiffAt ℝ ∞ (fun s : ℝ ↦ 1 - s ^ 2) t := contDiffAt_const.sub (contDiffAt_id.pow 2)
  have hs := (Real.contDiffAt_sqrt (sub_ne_zero.2 ht2.ne')).comp t hc
  change ContDiffAt ℝ ∞
    (fun s : ℝ ↦ (Real.sqrt (1 - s ^ 2) : ℂ) + (s : ℂ) * Complex.I) t
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp t hs).add
    (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)

private theorem uniqueDiff_ballClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (closedBall (0 : E) r) := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ hr.ne']
  exact nonempty_ball.2 hr

private theorem tendsto_sourcePhaseArc_jet (g : ℕ → ℂ → ℂ)
    (hg : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) closedDisc)
    (hj : ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (g n) closedDisc)
      (iteratedFDerivWithin ℝ k id closedDisc) atTop closedDisc) :
    let K := closedBall (0 : ℝ) (3 / 4)
    ∀ k, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (Complex.imCLM ∘ g n ∘ positivePhaseArc) K)
      (iteratedFDerivWithin ℝ k id K) atTop K := by
  let K := closedBall (0 : ℝ) (3 / 4)
  have hK : UniqueDiffOn ℝ K := uniqueDiff_ballClosed (by norm_num)
  have hC : ContDiffOn ℝ ∞ positivePhaseArc K := by
    intro x hx
    have hh := mem_closedBall_zero_iff.1 hx
    rw [Real.norm_eq_abs] at hh
    exact (positivePhaseArc_contDiffAt (hh.trans_lt (by norm_num))).contDiffWithinAt
  have hMap : MapsTo positivePhaseArc K closedDisc := by
    intro x hx
    apply sphere_subset_closedBall (positivePhaseArc_mem_discBoundary ?_)
    have hh := mem_closedBall_zero_iff.1 hx
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by norm_num)
  have hIn (k : ℕ) :
      TendstoUniformlyOn (fun _ : ℕ ↦ iteratedFDerivWithin ℝ k positivePhaseArc K)
        (iteratedFDerivWithin ℝ k positivePhaseArc K) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact .of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
  have hmaps : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, positivePhaseArc y ∈ closedDisc :=
    fun _ _ ↦ (show ∀ᶠ y in 𝓝[K] _, y ∈ K from self_mem_nhdsWithin).mono hMap
  have hg' (k : ℕ) := JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp
    (S := K) (K := K) (T := closedDisc) (L := closedDisc)
    (f := fun _ : ℕ ↦ positivePhaseArc) (f₀ := positivePhaseArc) (g := g) (g₀ := id)
    hK (uniqueDiff_ballClosed (by norm_num)) (isCompact_closedBall _ _) Subset.rfl Subset.rfl
    hC contDiffOn_id hMap hmaps (.of_forall fun _ ↦ hMap) (.of_forall fun _ ↦ hmaps)
    (.of_forall fun _ ↦ hC) hg hIn hj k
  have hG : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n ∘ positivePhaseArc) K :=
    hg.mono fun _ h ↦ h.comp hC hMap
  have heq : (Complex.imCLM : ℂ → ℝ) ∘ (id ∘ positivePhaseArc) = id :=
    funext positivePhaseArc_im
  dsimp only
  intro k
  have h := tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed hK (isCompact_closedBall _ _)
    Subset.rfl isOpen_univ Complex.imCLM.contDiff.contDiffOn
    (contDiffOn_id.comp hC hMap) (mapsTo_univ _ _)
    (.of_forall fun _ ↦ mapsTo_univ _ _) hG hg' k
  rwa [heq] at h

/-- All sufficiently close axial maps have one positive-real boundary point,
and the actual point tends to one. The maps need not lie on a differentiable
parameter family. -/
theorem exists_unique_sourcePositivePhase_of_affineJets (g : ℕ → ℂ → ℂ)
    (hg : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) closedDisc)
    (hj : ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (g n) closedDisc)
      (iteratedFDerivWithin ℝ k id closedDisc) atTop closedDisc) :
    ∃ w : ℕ → discBoundary, Tendsto (fun n ↦ (w n : ℂ)) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, ∀ z ∈ discBoundary,
        ((g n z).im = 0 ∧ 0 < (g n z).re) ↔ z = (w n : ℂ) := by
  let K := closedBall (0 : ℝ) (3 / 4)
  let S := closedBall (0 : ℝ) (1 / 2)
  let f (n : ℕ) := Complex.imCLM ∘ g n ∘ positivePhaseArc
  have hKS : S ⊆ ball (0 : ℝ) (3 / 4) := closedBall_subset_ball (by norm_num)
  have hKnhd (x : ℝ) (hx : x ∈ S) : K ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds (hKS hx)) ball_subset_closedBall
  have hfJet : ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) K)
      (iteratedFDerivWithin ℝ k id K) atTop K := tendsto_sourcePhaseArc_jet g hg hj
  have hfC : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) K := by
    filter_upwards [hg] with n hn
    have hC : ContDiffOn ℝ ∞ positivePhaseArc K := by
      intro x hx
      have hh := mem_closedBall_zero_iff.1 hx
      rw [Real.norm_eq_abs] at hh
      exact (positivePhaseArc_contDiffAt (hh.trans_lt (by norm_num))).contDiffWithinAt
    have hMap : MapsTo positivePhaseArc K closedDisc := by
      intro x hx
      have hh := mem_closedBall_zero_iff.1 hx
      rw [Real.norm_eq_abs] at hh
      exact sphere_subset_closedBall (positivePhaseArc_mem_discBoundary (hh.trans (by norm_num)))
    exact Complex.imCLM.contDiff.contDiffOn.comp (hn.comp hC hMap) (mapsTo_univ _ _)
  have hfD : ∀ᶠ n in atTop, ∀ x ∈ S, DifferentiableAt ℝ (f n) x :=
    hfC.mono fun _ hn x hx ↦ (hn.contDiffAt (hKnhd x hx)).differentiableAt (by simp)
  have hfV : TendstoUniformlyOn f id atTop K := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hfJet 0
  let L := continuousMultilinearCurryFin1 ℝ ℝ ℝ
  have heq (u : ℝ → ℝ) (x : ℝ) (hx : x ∈ K) :
      L (iteratedFDerivWithin ℝ 1 u K x) = fderivWithin ℝ u K x := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [L, continuousMultilinearCurryFin1_apply]
    have hc : UniqueDiffOn ℝ K := uniqueDiff_ballClosed (E := ℝ) (r := 3 / 4) (by norm_num)
    exact iteratedFDerivWithin_one_apply (f := u) (hc x hx) _
  have hfW : TendstoUniformlyOn (fun n ↦ fderivWithin ℝ (f n) K)
      (fderivWithin ℝ id K) atTop K :=
    ((L.isometry.uniformContinuous.comp_tendstoUniformlyOn (hfJet 1)).congr
      (.of_forall fun n x hx ↦ heq (f n) x hx)).congr_right (heq id)
  have hfW' : TendstoUniformlyOn (fun n x ↦ fderiv ℝ (f n) x)
      (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) atTop S := by
    refine ((hfW.mono (hKS.trans ball_subset_closedBall)).congr
      (.of_forall fun n x hx ↦ fderivWithin_of_mem_nhds (hKnhd x hx))).congr_right ?_
    intro x hx
    rw [fderivWithin_of_mem_nhds (hKnhd x hx), fderiv_id]
  obtain ⟨a, ha, hA⟩ := exists_eventually_unique_contact_of_uniformC1 (1 / 2) (by norm_num)
    f (ContinuousLinearEquiv.refl ℝ ℝ) hfD (hfV.mono (hKS.trans ball_subset_closedBall)) hfW'
  have harc (n : ℕ) (hn : a n ∈ S) : positivePhaseArc (a n) ∈ discBoundary := by
    have hh := mem_closedBall_zero_iff.1 hn
    rw [Real.norm_eq_abs] at hh
    exact positivePhaseArc_mem_discBoundary (hh.trans (by norm_num))
  classical
  let w (n : ℕ) : discBoundary := if h : a n ∈ S then ⟨positivePhaseArc (a n), harc n h⟩
    else ⟨1, by simp⟩
  have hw : ∀ᶠ n in atTop, (w n : ℂ) = positivePhaseArc (a n) :=
    hA.mono fun n hn ↦ by
      have hh : a n ∈ S := hn.1
      unfold w
      rw [dite_eq_left hh]
  have h1 : positivePhaseArc 0 = 1 := by simp [positivePhaseArc]
  have hwlim : Tendsto (fun n ↦ (w n : ℂ)) atTop (𝓝 1) := by
    rw [← h1]
    exact ((positivePhaseArc_contDiffAt (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto.comp
      ha).congr' (hw.mono fun _ hn ↦ hn.symm)
  have hgV : TendstoUniformlyOn g id atTop closedDisc := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hj 0
  refine ⟨w, hwlim, ?_⟩
  filter_upwards [hA, hw, Metric.tendstoUniformlyOn_iff.1 hgV (1 / 4) (by norm_num)]
    with n hn hwn hclose z hz
  have hcoord (x : ℂ) (hx : x ∈ discBoundary) :
      |(g n x).re - x.re| < 1 / 4 ∧ |(g n x).im - x.im| < 1 / 4 := by
    have h := hclose x (sphere_subset_closedBall hx)
    rw [id_eq, dist_eq_norm, norm_sub_rev] at h
    exact ⟨by simpa only [Complex.sub_re] using (abs_re_le_norm (g n x - x)).trans_lt h,
      by simpa only [Complex.sub_im] using (abs_im_le_norm (g n x - x)).trans_lt h⟩
  constructor
  · rintro ⟨him, hre⟩
    obtain ⟨hr, hzI⟩ := hcoord z hz
    rw [him, zero_sub, abs_neg] at hzI
    have hzR : 0 < z.re := by
      by_contra! hnr
      have hR : |z.re| < 1 / 4 := by rw [abs_of_nonpos hnr]; linarith [(abs_lt.1 hr).2]
      have hR2 : z.re ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.re) hR.le 2
      have hI2 : z.im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.im) hzI.le 2
      have hN := Complex.sq_norm_sub_sq_im z
      rw [mem_sphere_zero_iff_norm.1 hz, one_pow] at hN
      nlinarith
    have he := positivePhaseArc_im_eq hz hzR
    have hs : z.im ∈ S := mem_closedBall_zero_iff.2 (by rw [Real.norm_eq_abs]; linarith)
    have hzero : f n z.im = 0 := by
      change (g n (positivePhaseArc z.im)).im = 0
      rwa [he]
    exact (he.symm.trans (congrArg positivePhaseArc (hn.2.2 z.im hs hzero))).trans hwn.symm
  · intro he
    rw [he, hwn]
    refine ⟨hn.2.1, ?_⟩
    have hat := mem_closedBall_zero_iff.1 hn.1
    rw [Real.norm_eq_abs] at hat
    have hsq : (a n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a n)) hat 2
    have hrroot := Real.sq_sqrt (show 0 ≤ 1 - (a n) ^ 2 by linarith)
    have hr : 1 / 2 < (positivePhaseArc (a n)).re := by
      rw [positivePhaseArc_re]
      nlinarith [Real.sqrt_nonneg (1 - (a n) ^ 2)]
    have hc := (abs_lt.1 (hcoord _ (harc n hn.1)).1).1
    linarith

end JainFirst.PaperFaithful.Pearl2
