module

public import JainFirst.Floer.StripCore
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Smooth physical component tests in the original reference tube

The longitudinal derivative of the original end strip, read in the
supplied spatial tube at its zero section, is smooth wherever the tube
centre agrees with that strip. This follows from the actual smooth tube
and its prescribed vertical derivative frame.

A smooth left inverse of the ambient vertical derivative is used only
inside the proof. The result retains the
original fibre and the exact supplied spatial frame. No frame regularity,
weighted translation vector or phase-normalization law is assumed.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem reference_isOpen_openStrip : IsOpen openStrip :=
  isOpen_Ioo.preimage continuous_snd

private theorem reference_openStrip_subset_closedStrip : openStrip ⊆ closedStrip :=
  fun _ hz ↦ Ioo_subset_Icc_self hz

section Reference

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)

/-- The ambient vertical derivative of the actual supplied physical tube.
It serves only to prove smoothness of that tube's prescribed frame. -/
def referenceTubeAmbientVertical (z : Point) : E →L[ℝ] A :=
  fderiv ℝ (fun x : E ↦ i (S.tube (z, x))) 0

/-- Smoothness comes from the same tube, with no independent frame choice. -/
theorem contDiffOn_referenceTubeAmbientVertical :
    ContDiffOn ℝ ∞ (referenceTubeAmbientVertical S i) openStrip := by
  have ht : ContDiffOn ℝ ∞ (fun p : Point × E ↦ i (S.tube p))
      (openStrip ×ˢ ball 0 S.radius) :=
    (i.contMDiff.comp_contMDiffOn
      (S.tube_smooth.mono (prod_mono reference_openStrip_subset_closedStrip Subset.rfl))).contDiffOn
  have hd : ContDiffOn ℝ ∞
      (fun p : Point × E ↦ fderiv ℝ (fun x : E ↦ i (S.tube (p.1, x))) p.2)
      (openStrip ×ˢ ball 0 S.radius) := by
    refine ContDiffOn.fderiv_right (f := fun z x ↦ i (S.tube (z, x)))
      (n := ∞) isOpen_ball ?_
    have he : (Function.uncurry (fun z x ↦ i (S.tube (z, x))) : Point × E → A) =
        (fun p ↦ i (S.tube p)) := by
      funext p
      rcases p with ⟨z, x⟩
      rfl
    rw [he]
    simpa using ht
  exact hd.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun z hz ↦ ⟨hz, mem_ball_self S.radius_pos⟩)

/-- The matrix used in the smoothness proof is the ambient derivative of
the exact inverse physical frame already carried by the tube. -/
theorem referenceTubeAmbientVertical_apply {z : Point} (hz : z ∈ openStrip) (v : E) :
    referenceTubeAmbientVertical S i z v =
      mfderiv I 𝓘(ℝ, A) i (S.tube (z, 0)) ((S.frame 0 z).symm v) := by
  classical
  have hball : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  have ht : ContMDiffAt 𝓘(ℝ, Point × E) I ∞ S.tube (z, 0) :=
    ((S.tube_smooth.mono
      (prod_mono reference_openStrip_subset_closedStrip Subset.rfl)) (z, 0) ⟨hz, hball⟩).contMDiffAt
        ((reference_isOpen_openStrip.prod isOpen_ball).mem_nhds ⟨hz, hball⟩)
  have hf : MDifferentiableAt 𝓘(ℝ, E) I (fun x : E ↦ S.tube (z, x)) 0 :=
    (ht.comp 0 (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt
      (by simp)
  have he : (S.frame 0 z : E ≃L[ℝ] E) = S.tube_frame z 0 hball := by
    have h := S.frame_eq_tubeFrame S.zero_mem_region
      (reference_openStrip_subset_closedStrip hz)
    have hv : S.value 0 ⟨z, reference_openStrip_subset_closedStrip hz⟩ = (0 : E) :=
      congrArg (fun f : C₀(ClosedStripDomain, E) ↦
        f ⟨z, reference_openStrip_subset_closedStrip hz⟩) S.value.map_zero
    let F (a : E) : E ≃L[ℝ] E :=
      if ha : a ∈ ball 0 S.radius then S.tube_frame z a ha else ContinuousLinearEquiv.refl ℝ E
    have hF (a : E) (ha : a ∈ ball 0 S.radius) :
        F a = (S.tube_frame z a ha : E ≃L[ℝ] E) := by
      simp only [F, dite_eq_left ha]
    calc
      (S.frame 0 z : E ≃L[ℝ] E) = F (S.value 0 ⟨z, reference_openStrip_subset_closedStrip hz⟩) :=
        h.trans (hF _ (S.value_ball S.zero_mem_region _)).symm
      _ = F 0 := congrArg F hv
      _ = S.tube_frame z 0 hball := hF 0 hball
  have hd := mfderiv_comp_apply (0 : E) (i.contMDiff.mdifferentiableAt (by simp)) hf v
  rw [mfderiv_eq_fderiv] at hd
  change referenceTubeAmbientVertical S i z v =
    mfderiv I 𝓘(ℝ, A) i (S.tube (z, 0))
      (mfderiv 𝓘(ℝ, E) I (fun x : E ↦ S.tube (z, x)) 0 v) at hd
  have hsymm : ((S.frame 0 z : E ≃L[ℝ] E).symm v : E) =
      (mfderiv 𝓘(ℝ, E) I (fun x : E ↦ S.tube (z, x)) 0 v : E) :=
    (congrArg (fun L : E ≃L[ℝ] E ↦ L.symm v) he).trans
      (S.tube_frame_symm z 0 hball v)
  exact hd.trans (congrArg
    (fun a : E ↦ mfderiv I 𝓘(ℝ, A) i (S.tube (z, 0)) a) hsymm.symm)

/-- The same matrix is injective: the physical frame is an equivalence
and the actual ambient embedding is an immersion. -/
theorem referenceTubeAmbientVertical_injective {z : Point} (hz : z ∈ openStrip) :
    Injective (referenceTubeAmbientVertical S i z) := by
  intro v w h
  rw [referenceTubeAmbientVertical_apply S i hz,
    referenceTubeAmbientVertical_apply S i hz] at h
  exact (S.frame 0 z).symm.injective
    (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (S.tube (z, 0)) h)

variable {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

include i in
/-- On any smooth reparametrized window where the original reference tube
has the original strip as its centre, reading the true longitudinal
derivative in the prescribed tube frame is smooth. -/
theorem contDiffOn_reference_longitudinal
    (u : Strip D input output) {U : Set Point} (hUi : U ⊆ openStrip)
    (q : Point → Point) (hq : ContDiffOn ℝ ∞ q U) (hqi : MapsTo q U openStrip)
    (hcentre : ∀ z ∈ U, stripMap (S.map 0) (q z) = stripMap u.map z) :
    ContDiffOn ℝ ∞
      (fun z ↦ S.frame 0 (q z) (mfderiv IP I (stripMap u.map) z (1, 0))) U := by
  let V : Point → E →L[ℝ] A := fun z ↦ referenceTubeAmbientVertical S i (q z)
  let R : Point → A →L[ℝ] E := fun z ↦ cobordismFixedBoundary_smoothLeftInverse (V z)
  have hV : ContDiffOn ℝ ∞ V U :=
    (contDiffOn_referenceTubeAmbientVertical S i).comp hq hqi
  have hVi (z : Point) (hz : z ∈ U) : Injective (V z) :=
    referenceTubeAmbientVertical_injective S i (hqi hz)
  have hR : ContDiffOn ℝ ∞ R U :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV hVi
  have hu : ContDiffOn ℝ ∞ (i ∘ stripMap u.map) openStrip :=
    (i.contMDiff.comp_contMDiffOn (u.smooth.mono reference_openStrip_subset_closedStrip)).contDiffOn
  have hdu : ContDiffOn ℝ ∞
      (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z (1, 0)) U :=
    ((hu.fderiv_of_isOpen reference_isOpen_openStrip (by simp)).clm_apply contDiffOn_const).mono hUi
  refine (hR.clm_apply hdu).congr ?_
  intro z hz
  have hbase : S.tube (q z, 0) = stripMap u.map z := by
    have hc : stripMap (S.map 0) (q z) = S.tube (q z, 0) :=
      (S.map_zero (stripParameter (q z).1, chordParameter (q z).2)).trans
        (S.compactTube_pullback (q z) 0)
    exact hc.symm.trans (hcentre z hz)
  have hud := ((u.smooth.mono reference_openStrip_subset_closedStrip).contMDiffAt
    (reference_isOpen_openStrip.mem_nhds (hUi hz))).mdifferentiableAt (by simp)
  have hphys := mfderiv_comp_apply z (i.contMDiff.mdifferentiableAt (by simp)) hud (1, 0)
  rw [mfderiv_eq_fderiv] at hphys
  change fderiv ℝ (i ∘ stripMap u.map) z (1, 0) =
    mfderiv I 𝓘(ℝ, A) i (stripMap u.map z)
      (mfderiv IP I (stripMap u.map) z (1, 0)) at hphys
  have hinv := cobordismFixedBoundary_smoothLeftInverse_left (V z) (hVi z hz)
    (S.frame 0 (q z) (mfderiv IP I (stripMap u.map) z (1, 0)))
  change R z (referenceTubeAmbientVertical S i (q z)
    (S.frame 0 (q z) (mfderiv IP I (stripMap u.map) z (1, 0)))) = _ at hinv
  have hread : V z (S.frame 0 (q z) (mfderiv IP I (stripMap u.map) z (1, 0))) =
      fderiv ℝ (i ∘ stripMap u.map) z (1, 0) := by
    calc
      _ = mfderiv I 𝓘(ℝ, A) i (S.tube (q z, 0))
          ((S.frame 0 (q z) : E ≃L[ℝ] E).symm
            (S.frame 0 (q z) (mfderiv IP I (stripMap u.map) z (1, 0)))) :=
        referenceTubeAmbientVertical_apply S i (hqi hz) _
      _ = mfderiv I 𝓘(ℝ, A) i (S.tube (q z, 0))
          (mfderiv IP I (stripMap u.map) z (1, 0)) :=
        congrArg (fun a : E ↦ mfderiv I 𝓘(ℝ, A) i (S.tube (q z, 0)) a)
          ((S.frame 0 (q z) : E ≃L[ℝ] E).symm_apply_apply _)
      _ = mfderiv I 𝓘(ℝ, A) i (stripMap u.map z)
          (mfderiv IP I (stripMap u.map) z (1, 0)) :=
        congrArg (fun p : M ↦ (mfderiv I 𝓘(ℝ, A) i p : E →L[ℝ] A)
          (mfderiv IP I (stripMap u.map) z (1, 0))) hbase
      _ = _ := hphys.symm
  exact hinv.symm.trans (congrArg (R z) hread)

include i in
/-- The component window used in continuation gluing is a fixed
longitudinal translate. Its true reference-frame field is smooth without
an additional frame-regularity hypothesis. -/
theorem contDiffOn_shifted_reference_longitudinal
    (u : Strip D input output) (r : ℝ) {U : Set Point} (hUi : U ⊆ openStrip)
    (hcentre : ∀ z ∈ U,
      stripMap (S.map 0) (z.1 + r, z.2) = stripMap u.map z) :
    ContDiffOn ℝ ∞
      (fun z ↦ S.frame 0 (z.1 + r, z.2)
        (mfderiv IP I (stripMap u.map) z (1, 0))) U :=
  contDiffOn_reference_longitudinal S i u hUi (fun z ↦ (z.1 + r, z.2))
    ((contDiffOn_fst.add contDiffOn_const).prodMk contDiffOn_snd)
    (fun z hz ↦ by change z ∈ openStrip; exact hUi hz) hcentre

end Reference

end JainFirst.Unconditional.ContinuationPhysicalPhase
