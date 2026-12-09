module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedEndAreaCutoff
public import JainFirst.StripRelativeClassSmooth
import all JainFirst.StripRelativeClassSmooth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-! Area bounds and convergence for the longitudinal end cutoff. -/

public noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open JainFirst.Floer JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "P" => 𝓘(ℝ, Point)
local notation "T" => Icc (0 : ℝ) 1

/-- The open part of the end beyond a fixed signed depth. -/
@[expose] def cappedEndInterior (out : Bool) (A : ℝ) : Set Point :=
  {q | A < signedStripTailLength out q} ∩ openStrip

theorem isOpen_cappedEndInterior (out : Bool) (A : ℝ) : IsOpen (cappedEndInterior out A) :=
  (isOpen_lt continuous_const (contDiff_signedStripTailLength out).continuous).inter
    (isOpen_Ioo.preimage continuous_snd)

private theorem closedStrip_mem_nhds_of_cappedEndInterior {out : Bool} {A : ℝ} {q : Point}
    (hq : q ∈ cappedEndInterior out A) : closedStrip ∈ 𝓝 q :=
  Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq.2)
    (fun _ hx ↦ Ioo_subset_Icc_self hx)

private theorem integrableOn_exp_abs_cappedEndInterior {κ A : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A)
    (out : Bool) :
    IntegrableOn (fun q : Point ↦ Real.exp (-κ * |q.1|)) (cappedEndInterior out A) := by
  let S : Set ℝ := {s | A < signedStripTailLength out (s, 0)}
  have he : cappedEndInterior out A = S ×ˢ Ioo 0 1 := rfl
  have hS : IntegrableOn (fun s : ℝ ↦ Real.exp (-κ * |s|)) S := by
    cases out
    · change IntegrableOn (fun s : ℝ ↦ Real.exp (-κ * |s|)) (Ioi A)
      exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) A).congr_fun
        (fun s hs ↦ by rw [abs_of_nonneg (hA.trans hs.le)]) measurableSet_Ioi
    · have hset : S = Iio (-A) := by
        ext s
        change A < -s ↔ s < -A
        constructor <;> intro h <;> linarith
      rw [hset]
      refine ((integrableOn_exp_mul_Iic hκ (-A)).mono_set Iio_subset_Iic_self).congr_fun ?_
        measurableSet_Iio
      intro s hs
      have hs' : s ≤ 0 := by linarith [show s < -A from hs]
      change Real.exp (κ * s) = Real.exp (-κ * |s|)
      rw [abs_of_nonpos hs']
      congr 1
      ring
  have ht : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 1) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_Icc : IsCompact (T))).mono_set
      Ioo_subset_Icc_self
  rw [he, IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  simpa only [mul_one] using hS.mul_prod ht

variable {V E H M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

local notation "J" => 𝓘(ℝ, ℝ × V)
local notation "Alt" => ((ℝ × V) [⋀^Fin 2]→L[ℝ] ℝ)

private def endAreaPullback (form : SmoothTwoForm I M) (Φ : ℝ × V → M) (q : ℝ × V) : Alt :=
  ContinuousAlternatingMap.inCoordinates (ℝ × V) ℝ q q q q (mpullback J I Φ form.val q)

private theorem continuousOn_endAreaPullback (form : SmoothTwoForm I M)
    (Φ : ℝ × V → M) {U : Set (ℝ × V)} (hU : IsOpen U) (hΦ : ContMDiffOn J I ∞ Φ U) :
    ContinuousOn (endAreaPullback form Φ) U := by
  intro p hp
  let β := mpullback J I Φ form.val
  let σ (q : ℝ × V) : TotalSpace Alt
      (fun z : ℝ × V ↦ TangentSpace J z [⋀^Fin 2]→L[ℝ] Bundle.Trivial (ℝ × V) ℝ z) :=
    ⟨q, β q⟩
  have h : ContMDiffAt J ((J).prod 𝓘(ℝ, Alt)) ∞ σ p :=
    form.contMDiff.contMDiffAt.mpullback_form ((hΦ p hp).contMDiffAt (hU.mem_nhds hp)) (by simp)
  have hc := ((continuousAt_continuousAlternatingMap_bundle (F₁ := ℝ × V) (F₂ := ℝ) σ).mp
    h.continuousAt).2.continuousWithinAt (s := U)
  have he (q : ℝ × V) : ContinuousAlternatingMap.inCoordinates (ℝ × V) ℝ p q p q (β q) =
      endAreaPullback form Φ q := by
    simp only [endAreaPullback, β, ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization (ℝ × V) ℝ, Bundle.Trivial.continuousLinearMapAt_trivialization,
      TangentBundle.symmL_model_space]
  simpa only [σ, he] using hc

private theorem exists_bound_endAreaPullback [ProperSpace V] (form : SmoothTwoForm I M)
    (Φ : ℝ × V → M) {ρ r : ℝ} (hrρ : r < ρ)
    (hΦ : ContMDiffOn J I ∞ Φ ((univ : Set ℝ) ×ˢ ball (0 : V) ρ)) :
    ∃ B > (0 : ℝ), ∀ q : ℝ × V, q.1 ∈ T → ‖q.2‖ ≤ r → ‖endAreaPullback form Φ q‖ ≤ B := by
  let K := T ×ˢ closedBall (0 : V) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : K ⊆ (univ : Set ℝ) ×ˢ ball (0 : V) ρ := by
    intro q hq
    exact ⟨mem_univ _, closedBall_subset_ball hrρ hq.2⟩
  have hc := continuousOn_endAreaPullback form Φ (isOpen_univ.prod isOpen_ball) hΦ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  exact ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun q ht hv ↦
    (hB q ⟨ht, mem_closedBall_zero_iff.mpr hv⟩).trans (le_max_right _ _)⟩

private theorem planeAreaDensity_cappedEndMap (form : SmoothTwoForm I M)
    (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R a : ℝ) (q : Point)
    (hΦ : MDifferentiableAt J I Φ (q.2, cappedEndFibre w out R a q))
    (hw : DifferentiableAt ℝ (cappedEndFibre w out R a) q) :
    planeAreaDensity form.val (cappedEndMap Φ w out R a) q =
      endAreaPullback form Φ (q.2, cappedEndFibre w out R a q)
        ![(0, fderiv ℝ (cappedEndFibre w out R a) q (1, 0)),
          (1, fderiv ℝ (cappedEndFibre w out R a) q (0, 1))] := by
  let g : Point → ℝ × V := fun x ↦ (x.2, cappedEndFibre w out R a x)
  let D := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ (cappedEndFibre w out R a) q)
  have hD : HasMFDerivAt P J g q D :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_snd.prodMk hw.hasFDerivAt)
  have he (z : TangentSpace P q) :
      mfderiv P I (Φ ∘ g) q z = mfderiv J I Φ (g q) (D z) := by
    refine (DFunLike.congr_fun (mfderiv_comp q hΦ hD.mdifferentiableAt) z).trans ?_
    exact congrArg (mfderiv J I Φ (g q)) (DFunLike.congr_fun hD.mfderiv z)
  change planeAreaDensity form.val (Φ ∘ g) q = _
  calc
    _ = form.val (Φ (g q)) ![mfderiv J I Φ (g q) (D (1, 0)), mfderiv J I Φ (g q) (D (0, 1))] :=
      congrArg₂ (fun u v ↦ form.val (Φ (g q)) ![u, v]) (he (1, 0)) (he (0, 1))
    _ = _ := by
      simp only [endAreaPullback, ContinuousAlternatingMap.inCoordinates,
        Bundle.Trivial.eq_trivialization (ℝ × V) ℝ, Bundle.Trivial.continuousLinearMapAt_trivialization,
        TangentBundle.symmL_model_space, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        ContinuousLinearMap.compContinuousAlternatingMap_coe, ContinuousLinearMap.id_apply, Function.comp_def]
      change _ = mpullback J I Φ form.val (g q) ![D (1, 0), D (0, 1)]
      exact (mpullback_apply_pair Φ form.val (g q) (D (1, 0)) (D (0, 1))).symm

private theorem planeAreaDensity_congr_nhds (form : SmoothTwoForm I M)
    {f g : Point → M} {q : Point} (h : f =ᶠ[𝓝 q] g) :
    planeAreaDensity form.val f q = planeAreaDensity form.val g q := by
  have hd (v : Point) : (mfderiv P I f q v : E) = (mfderiv P I g q v : E) :=
    DFunLike.congr_fun (h.mfderiv_eq (I := P) (I' := I)) v
  let D (u : Point → M) (v : Point) : E := mfderiv P I u q v
  have he : ((f q, D f (1, 0), D f (0, 1)) : M × E × E) =
      (g q, D g (1, 0), D g (0, 1)) :=
    Prod.ext h.self_of_nhds (Prod.ext (hd (1, 0)) (hd (0, 1)))
  exact congrArg (fun x : M × E × E ↦ form.val x.1 ![x.2.1, x.2.2]) he

/-- Past the cutoff band the rank-one chord tail has zero area density. -/
theorem cappedEndAreaDensity_after (form : SmoothTwoForm I M)
    (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (R : ℝ) {q : Point} {ρ : ℝ}
    (hρ : 0 < ρ) (hΦ : ContMDiffOn J I ∞ Φ ((univ : Set ℝ) ×ˢ ball (0 : V) ρ))
    (hq : R + 1 < signedStripTailLength out q) :
    planeAreaDensity form.val (cappedEndMap Φ w out R 1) q = 0 := by
  let g : Point → ℝ × V := fun p ↦ (p.2, 0)
  have he : cappedEndMap Φ w out R 1 =ᶠ[𝓝 q] (Φ ∘ g) := by
    filter_upwards [(isOpen_lt continuous_const
      (contDiff_signedStripTailLength out).continuous).mem_nhds hq] with p hp
    exact cappedEndMap_after Φ w out R hp.le
  have hD : HasFDerivAt g ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Point →L[ℝ] V)) q :=
    hasFDerivAt_snd.prodMk (hasFDerivAt_const (0 : V) q)
  have hG := hasMFDerivAt_iff_hasFDerivAt.2 hD
  have hg : g q ∈ (univ : Set ℝ) ×ˢ ball (0 : V) ρ := ⟨mem_univ _, mem_ball_self hρ⟩
  have hΦq := ((hΦ _ hg).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hg)).mdifferentiableAt
    (by simp)
  have hs : mfderiv P I (Φ ∘ g) q (1, 0) = 0 := by
    refine (DFunLike.congr_fun (mfderiv_comp q hΦq hG.mdifferentiableAt) (1, 0)).trans ?_
    have hz : mfderiv P J g q (1, 0) = 0 := DFunLike.congr_fun hG.mfderiv (1, 0)
    exact (congrArg (mfderiv J I Φ (g q)) hz).trans (map_zero _)
  rw [planeAreaDensity_congr_nhds form he, planeAreaDensity, hs]
  exact (form.val ((Φ ∘ g) q)).toAlternatingMap.map_coord_zero 0 rfl

/-- One integrable exponential dominates the area densities of all translates
and homotopy parameters. The derivative in the longitudinal direction is small
while the transverse derivative includes the derivative of the chord. -/
theorem exists_norm_cappedEndAreaDensity_le [ProperSpace V] (form : SmoothTwoForm I M)
    (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (A : ℝ) {ρ r C κ : ℝ}
    (hrρ : r < ρ) (hC : 0 < C) (hκ : 0 < κ)
    (hΦ : ContMDiffOn J I ∞ Φ ((univ : Set ℝ) ×ˢ ball (0 : V) ρ))
    (hw : ContDiffOn ℝ ∞ w (cappedEndInterior out A))
    (hr : ∀ q ∈ cappedEndInterior out A, ‖w q‖ ≤ r)
    (hjet : ∀ q ∈ cappedEndInterior out A,
      ‖w q‖ + ‖fderivWithin ℝ w closedStrip q‖ ≤ C * Real.exp (-κ * |q.1|)) :
    ∃ B > (0 : ℝ), ∀ R a : ℝ, a ∈ T → ∀ q ∈ cappedEndInterior out A,
      ‖planeAreaDensity form.val (cappedEndMap Φ w out R a) q‖ ≤ B * Real.exp (-κ * |q.1|) := by
  obtain ⟨K, hK, hbound⟩ := exists_bound_endAreaPullback form Φ hrρ hΦ
  obtain ⟨L, hL, hder⟩ := exists_norm_fderiv_cappedEndFibre_le (V := V)
  let C₁ := L * C
  have hC₁ : 0 < C₁ := mul_pos hL hC
  refine ⟨K * C₁ * (1 + C₁), by positivity, fun R a ha q hq ↦ ?_⟩
  let v := cappedEndFibre w out R a q
  let D := fderiv ℝ (cappedEndFibre w out R a) q
  let η := Real.exp (-κ * |q.1|)
  have hqT : q.2 ∈ T := Ioo_subset_Icc_self hq.2
  have hv : ‖v‖ ≤ r := (norm_cappedEndFibre_le w out R a ha q).trans (hr q hq)
  have hwq : DifferentiableAt ℝ w q :=
    ((hw q hq).contDiffAt ((isOpen_cappedEndInterior out A).mem_nhds hq)).differentiableAt (by simp)
  have hχ := (contDiff_cappedEndWeight out R a).differentiable (by simp) q
  have hΦq : MDifferentiableAt J I Φ (q.2, v) := by
    have hp : (q.2, v) ∈ (univ : Set ℝ) ×ˢ ball (0 : V) ρ :=
      ⟨mem_univ _, mem_ball_zero_iff.mpr (hv.trans_lt hrρ)⟩
    exact ((hΦ _ hp).contMDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt (by simp)
  rw [planeAreaDensity_cappedEndMap form Φ w out R a q hΦq (hχ.smul hwq)]
  have hj := hjet q hq
  rw [fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_cappedEndInterior hq)] at hj
  have hD : ‖D‖ ≤ C₁ * η := by
    change ‖fderiv ℝ (cappedEndFibre w out R a) q‖ ≤ _
    exact (hder out R a ha w q hwq).trans ((mul_le_mul_of_nonneg_left hj hL.le).trans_eq
      (mul_assoc L C η).symm)
  have hη : η ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))
  have hD' : ‖D‖ ≤ C₁ := hD.trans ((mul_le_mul_of_nonneg_left hη hC₁.le).trans_eq (mul_one _))
  have hds : ‖((0, D (1, 0)) : ℝ × V)‖ ≤ C₁ * η := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact (by simpa using D.le_opNorm ((1, 0) : Point) : ‖D (1, 0)‖ ≤ ‖D‖).trans hD
  have hdt : ‖((1, D (0, 1)) : ℝ × V)‖ ≤ 1 + C₁ := by
    rw [Prod.norm_def, norm_one]
    apply max_le (by linarith)
    have he : ‖D (0, 1)‖ ≤ ‖D‖ := by simpa using D.le_opNorm ((0, 1) : Point)
    exact he.trans (hD'.trans (by linarith))
  let β : Alt := endAreaPullback form Φ (q.2, v)
  change ‖β ![(0, D (1, 0)), (1, D (0, 1))]‖ ≤ _
  calc
    _ ≤ ‖β‖ * (‖((0, D (1, 0)) : ℝ × V)‖ * ‖((1, D (0, 1)) : ℝ × V)‖) := by
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
        β.le_opNorm ![(0, D (1, 0)), (1, D (0, 1))]
    _ ≤ K * ((C₁ * η) * (1 + C₁)) := mul_le_mul (hbound (q.2, v) hqT hv)
      (mul_le_mul hds hdt (norm_nonneg _) (by positivity)) (by positivity) hK.le
    _ = _ := by change _ = K * C₁ * (1 + C₁) * η; ring

/-- The end integrals of the cutoff maps converge to the original end integral.
In particular both the cutoff and original densities are integrable. -/
theorem cappedEndArea_converges [ProperSpace V] (form : SmoothTwoForm I M)
    (Φ : ℝ × V → M) (w : Point → V) (out : Bool) (A : ℝ) (hA : 0 ≤ A) {ρ r C κ : ℝ}
    (hrρ : r < ρ) (hC : 0 < C) (hκ : 0 < κ)
    (hΦ : ContMDiffOn J I ∞ Φ ((univ : Set ℝ) ×ˢ ball (0 : V) ρ))
    (hw : ContDiffOn ℝ ∞ w (cappedEndInterior out A))
    (hr : ∀ q ∈ cappedEndInterior out A, ‖w q‖ ≤ r)
    (hjet : ∀ q ∈ cappedEndInterior out A,
      ‖w q‖ + ‖fderivWithin ℝ w closedStrip q‖ ≤ C * Real.exp (-κ * |q.1|)) :
    (∀ R a : ℝ, a ∈ T →
      IntegrableOn (planeAreaDensity form.val (cappedEndMap Φ w out R a)) (cappedEndInterior out A)) ∧
    IntegrableOn (planeAreaDensity form.val (fun q ↦ Φ (q.2, w q))) (cappedEndInterior out A) ∧
    Tendsto (fun R : ℝ ↦ ∫ q in cappedEndInterior out A,
        planeAreaDensity form.val (cappedEndMap Φ w out R 1) q) atTop
      (𝓝 (∫ q in cappedEndInterior out A, planeAreaDensity form.val (fun x ↦ Φ (x.2, w x)) q)) := by
  let U := cappedEndInterior out A
  let μ : Measure Point := volume.restrict U
  let f (R a : ℝ) := planeAreaDensity form.val (cappedEndMap Φ w out R a)
  let f₀ := planeAreaDensity form.val (fun q ↦ Φ (q.2, w q))
  have hU : IsOpen U := isOpen_cappedEndInterior out A
  have hmeas (R a : ℝ) (ha : a ∈ T) : AEStronglyMeasurable (f R a) μ := by
    have hsmooth := contMDiffOn_cappedEndMap Φ w out R a ha hΦ hw
      (fun q hq ↦ (hr q hq).trans_lt hrρ)
    exact ((form.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv hU
      (hsmooth.of_le (by simp)) (1, 0) (0, 1)).aestronglyMeasurable hU.measurableSet
  obtain ⟨B, _, hB⟩ := exists_norm_cappedEndAreaDensity_le form Φ w out A hrρ hC hκ hΦ hw hr hjet
  let b := fun q : Point ↦ B * Real.exp (-κ * |q.1|)
  have hb : Integrable b μ := (integrableOn_exp_abs_cappedEndInterior hκ hA out).const_mul B
  have hdom (R a : ℝ) (ha : a ∈ T) : ∀ᵐ q ∂μ, ‖f R a q‖ ≤ b q := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with q hq
    exact hB R a ha q hq
  have hint (R a : ℝ) (ha : a ∈ T) : Integrable (f R a) μ := hb.mono' (hmeas R a ha) (hdom R a ha)
  have hzero : f 0 0 = f₀ := by
    change planeAreaDensity form.val (cappedEndMap Φ w out 0 0) = _
    rw [show cappedEndMap Φ w out 0 0 = (fun q ↦ Φ (q.2, w q)) from
      funext (cappedEndMap_at_zero Φ w out 0)]
  have horiginal : Integrable f₀ μ := by
    rw [← hzero]
    exact hint 0 0 (by norm_num)
  refine ⟨hint, horiginal, ?_⟩
  change Tendsto (fun R : ℝ ↦ ∫ q, f R 1 q ∂μ) atTop (𝓝 (∫ q, f₀ q ∂μ))
  apply tendsto_integral_filter_of_dominated_convergence b
    (Eventually.of_forall fun R ↦ hmeas R 1 (by norm_num))
    (Eventually.of_forall fun R ↦ hdom R 1 (by norm_num)) hb
  apply Eventually.of_forall
  intro q
  refine (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ f₀ q) atTop (𝓝 (f₀ q))).congr' ?_
  filter_upwards [eventually_gt_atTop (signedStripTailLength out q)] with R hR
  have he : cappedEndMap Φ w out R 1 =ᶠ[𝓝 q] (fun p ↦ Φ (p.2, w p)) := by
    filter_upwards [(isOpen_lt (contDiff_signedStripTailLength out).continuous continuous_const).mem_nhds hR] with p hp
    exact cappedEndMap_before Φ w out R 1 (le_of_lt hp)
  change planeAreaDensity form.val (fun p ↦ Φ (p.2, w p)) q =
    planeAreaDensity form.val (cappedEndMap Φ w out R 1) q
  exact (planeAreaDensity_congr_nhds form he).symm

end JainFirst.Unconditional.Extraction.EnergyArea
