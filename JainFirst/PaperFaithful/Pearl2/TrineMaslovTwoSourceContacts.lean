module

public import JainFirst.PaperFaithful.Pearl2.TrineMarkedNormalizationConvergence
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
public import JainFirst.PaperFaithful.Pearl2.TrineDiagonalContactPersistence
public import JainFirst.Floer.SpatialJetOperations
import JainFirst.StripBubble4Regularity
import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout

/-! The measured complementary-factor contact and the literal first
mark give a source normalization for the varying discs. The normalization
preserves all affine closed-source jets in the extracted limit. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private def centreContactL (i : Fin 3) : V →L[ℝ] ℂ :=
  ((ContinuousLinearMap.proj (2 : Fin 3)).comp
    ((triangleShear 0).comp (triangleFactorRotation i).symm.toContinuousLinearMap)).restrictScalars ℝ

private theorem centreContactL_apply (i : Fin 3) (v : V) : centreContactL i v = markedCentreContact i v := rfl

private def centreScale : ℂ := -2 * Complex.I * trineDiscScale

private theorem centreScale_ne : centreScale ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) trineDiscScale_ne_zero

private theorem centreContactL_triangleDisc (i : Fin 3) (z : ℂ) :
    centreContactL i (triangleDiscCoordinates i z) = centreScale * z := by
  rw [centreContactL_apply, markedCentreContact, triangleDiscCoordinates,
    ContinuousLinearEquiv.symm_apply_apply, triangleShear_apply]
  change -Complex.I * (trineDiscScale * z - -(trineDiscScale * z)) = _
  unfold centreScale
  ring

private def centreScaleEquiv : ℂ ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 centreScale centreScale_ne)).restrictScalars ℝ

private theorem centreScaleEquiv_apply (z : ℂ) : centreScaleEquiv z = centreScale * z := by
  simp only [centreScaleEquiv, ContinuousLinearEquiv.restrictScalars_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
  exact mul_comm _ _

private theorem closedDisc_uniqueDiff : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ one_ne_zero]
  exact nonempty_ball.2 one_pos

/-- Compact-uniform affine jets towards the axial map select one true
contact throughout the closed disc. The selected centre tends to zero. -/
theorem exists_unique_trineContact_of_affineJets (i : Fin 3) (f : ℕ → ℂ → V)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) closedDisc)
    (hjets : ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc) :
    ∃ a : ℕ → Complex.UnitDisc, Tendsto (fun n ↦ ((a n : Complex.UnitDisc) : ℂ)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, markedCentreContact i (f n (a n)) = 0 ∧
        ∀ z ∈ closedDisc, markedCentreContact i (f n z) = 0 → z = (a n : ℂ) := by
  let L := centreScaleEquiv.symm.toContinuousLinearMap.comp (centreContactL i)
  let g (n : ℕ) := L ∘ f n
  have hbase : L ∘ triangleDiscCoordinates i = id := by
    funext z
    change centreScaleEquiv.symm (centreContactL i (triangleDiscCoordinates i z)) = z
    rw [centreContactL_triangleDisc, ← centreScaleEquiv_apply, centreScaleEquiv.symm_apply_apply]
  have hmod : ContDiff ℝ ∞ (triangleDiscCoordinates i) :=
    (differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ
  have hj : ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (g n) closedDisc)
      (iteratedFDerivWithin ℝ k id closedDisc) atTop closedDisc := by
    intro k
    have h := tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed closedDisc_uniqueDiff
      (isCompact_closedBall _ _) Subset.rfl isOpen_univ L.contDiff.contDiffOn
      hmod.contDiffOn (mapsTo_univ _ _) (.of_forall fun _ ↦ mapsTo_univ _ _)
      (hf.mono fun _ h z hz ↦ h z hz) hjets k
    rwa [hbase] at h
  have hV : TendstoUniformlyOn g id atTop closedDisc := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hj 0
  have hD := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
    (HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
      (fun _ hz ↦ closedDisc_uniqueDiff _ hz) (hj 1).tendstoLocallyUniformlyOn)
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ openDisc := closedBall_subset_ball (by norm_num)
  have hDiff : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) (1 / 2), DifferentiableAt ℝ (g n) z := by
    filter_upwards [hf] with n hn z hz
    have hnear : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds (hsub hz)) ball_subset_closedBall
    exact (L.contDiff.contDiffAt.comp z (hn.contDiffAt hnear)).differentiableAt (by simp)
  have hD' : TendstoUniformlyOn (fun n z ↦ fderiv ℝ (g n) z)
      (fun z ↦ (ContinuousLinearMap.id ℝ ℂ)) atTop (closedBall (0 : ℂ) (1 / 2)) := by
    refine ((hD.mono (hsub.trans ball_subset_closedBall)).congr
      (Eventually.of_forall fun n z hz ↦ fderivWithin_of_mem_nhds
        (mem_of_superset (isOpen_ball.mem_nhds (hsub hz)) ball_subset_closedBall))).congr_right ?_
    intro z hz
    rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds (hsub hz)) ball_subset_closedBall),
      fderiv_id]
  obtain ⟨a, ha, hu⟩ := exists_eventually_unique_contact_of_uniformC1 (1 / 2) (by norm_num)
    g (ContinuousLinearEquiv.refl ℝ ℂ) hDiff (hV.mono (hsub.trans ball_subset_closedBall)) hD'
  classical
  let b (n : ℕ) : Complex.UnitDisc := if h : ‖a n‖ < 1 then Complex.UnitDisc.mk (a n) h else 0
  have hb : ∀ᶠ n in atTop, (b n : ℂ) = a n := by
    filter_upwards [hu] with n hn
    have hr : ‖a n‖ < 1 := (mem_closedBall_zero_iff.1 hn.1).trans_lt (by norm_num)
    change ((if h : ‖a n‖ < 1 then Complex.UnitDisc.mk (a n) h else 0 : Complex.UnitDisc) : ℂ) = a n
    simp only [dite_eq_left hr, Complex.UnitDisc.coe_mk]
  have hE (n : ℕ) (z : ℂ) : g n z = 0 ↔ markedCentreContact i (f n z) = 0 := by
    change centreScaleEquiv.symm (centreContactL i (f n z)) = 0 ↔ _
    rw [centreScaleEquiv.symm.map_eq_zero_iff, centreContactL_apply]
  refine ⟨b, ha.congr' (hb.mono fun _ h ↦ h.symm), ?_⟩
  filter_upwards [hu, hb, Metric.tendstoUniformlyOn_iff.1 hV (1 / 2) (by norm_num)]
    with n hn hbn hval
  refine ⟨(hE n _).1 (hbn.symm ▸ hn.2.1), ?_⟩
  intro z hz hzero
  have hgz := (hE n z).2 hzero
  have hnr : ‖z‖ < 1 / 2 := by simpa only [id_eq, hgz, dist_zero_right] using hval z hz
  exact (hn.2.2 z (mem_closedBall_zero_iff.2 hnr.le) hgz).trans hbn.symm

/-- Apply the actual automorphism sending the measured contact to zero
and the given first mark to one. Both points are pinned across the limit. -/
theorem exists_marked_normalized_affineJets (i : Fin 3) (f : ℕ → ℂ → V)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) closedDisc)
    (hjets : ∀ k, TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) closedDisc)
      (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc)
    (w : ℕ → discBoundary) (hw : Tendsto (fun n ↦ (w n : ℂ)) atTop (𝓝 1)) :
    ∃ σ : ℕ → DiscAutomorphism, (∀ n, (σ n).invFun 1 = w n) ∧
      (∀ᶠ n in atTop, ∀ z ∈ closedDisc,
        markedCentreContact i (f n ((σ n).invFun z)) = 0 ↔ z = 0) ∧
      ∀ k, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (f n ∘ (σ n).invFun) closedDisc)
        (iteratedFDerivWithin ℝ k (triangleDiscCoordinates i) closedDisc) atTop closedDisc := by
  obtain ⟨a, ha, hA⟩ := exists_unique_trineContact_of_affineJets i f hf hjets
  let σ (n : ℕ) := DiscAutomorphism.markedNormalization (a n) (w n)
  have haD (n : ℕ) : (a n : ℂ) ∈ closedDisc :=
    mem_closedBall_zero_iff.2 (a n).norm_lt_one.le
  have ha0 (n : ℕ) : (σ n).invFun 0 = a n := by
    have he := (σ n).inverse.1 (haD n)
    rwa [DiscAutomorphism.markedNormalization_center (a n) (w n)] at he
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro n
    have he := (σ n).inverse.1 (sphere_subset_closedBall (w n).property)
    rwa [DiscAutomorphism.markedNormalization_mark (a n) (w n)] at he
  · filter_upwards [hA] with n hn z hz
    constructor
    · intro h
      have he := hn.2 _ ((σ n).mapsTo_closed_inv hz) h
      rw [← (σ n).inverse.2 hz, he]
      exact DiscAutomorphism.markedNormalization_center _ _
    · rintro rfl
      rw [ha0]
      exact hn.1
  · intro k
    have hmod : ContDiffOn ℝ ∞ (triangleDiscCoordinates i) closedDisc :=
      (differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ |>.contDiffOn
    exact tendstoUniformlyOn_iteratedFDerivWithin_comp (T := closedDisc) (L := closedDisc)
      closedDisc_uniqueDiff closedDisc_uniqueDiff (isCompact_closedBall _ _)
      Subset.rfl Subset.rfl contDiffOn_id hmod (mapsTo_id _)
      (fun _ _ ↦ self_mem_nhdsWithin)
      (.of_forall fun n ↦ (σ n).mapsTo_closed_inv)
      (.of_forall fun n z _ ↦
        (show ∀ᶠ y in 𝓝[closedDisc] z, y ∈ closedDisc from self_mem_nhdsWithin).mono
          fun _ hz ↦ (σ n).mapsTo_closed_inv hz)
      (.of_forall fun n z hz ↦ (σ n).symm.contDiffOn_closedDisc z hz)
      (hf.mono fun _ h z hz ↦ h z hz) (DiscAutomorphism.markedNormalization_inverse_jets a w ha hw)
      hjets k

end JainFirst.PaperFaithful.Pearl2.Incidence
