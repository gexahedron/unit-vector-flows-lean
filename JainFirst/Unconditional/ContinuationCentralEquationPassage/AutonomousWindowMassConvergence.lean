module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousTailMass
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.RealJets
public import JainFirst.StripBubble4Regularity
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ResidualWindowVanishing
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroHamiltonian
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Compact window masses of actual autonomous limits. The closed-strip
first jets give local density control at both edges by the same chart
formula, and only the null source edges are omitted in the integral. The
original continuation mass is counted on the literal shifted window. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- At each point of the closed strip, including either edge, the chart
formula provides a finite limit of the physical densities along nearby
interior evaluations. At an interior point it gives the intrinsic density. -/
private theorem window_density_joint
    (hω : form.IsNondegenerate)
    {f : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hf : ∀ n, ContMDiffOn IR I 1 (f n) closedStrip)
    (hv : ContMDiffOn IR I 1 v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn f v atTop (closedStrip ∩ V))
    (hj : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ f n) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source))
    {x : R2} (hx : x ∈ closedStrip ∩ V) :
    ∃ B : ℝ, Tendsto (fun q : ℕ × R2 ↦ continuationLimitDensity D (f q.1) q.2)
      (atTop ×ˢ 𝓝[(closedStrip ∩ V) ∩ openStrip] x) (𝓝 B) ∧
      (x ∈ openStrip → B = continuationLimitDensity D v x) := by
  let p := v x
  let χ := extChartAt I p
  let S := closedStrip ∩ V
  have hp : v x ∈ χ.source := mem_extChartAt_source p
  obtain ⟨O,hO,hEq⟩ := (_root_.continuousOn_iff'.1 hv.continuousOn) χ.source
    (isOpen_extChartAt_source p)
  let U := V ∩ O
  let T := closedStrip ∩ U
  have hU : IsOpen U := hV.inter hO
  have hT : T = S ∩ v ⁻¹' χ.source := by
    calc T = S ∩ O := by simp only [T,U,S,inter_assoc]
      _ = O ∩ S := inter_comm _ _
      _ = v ⁻¹' χ.source ∩ S := hEq.symm
      _ = _ := inter_comm _ _
  have hxT : x ∈ T := hT.symm ▸ ⟨hx,hp⟩
  have hTsub : T ⊆ S := fun _ hz ↦ ⟨hz.1,hz.2.1⟩
  have hchart : MapsTo v T χ.source := fun z hz ↦ (show z ∈ S ∩ v ⁻¹' χ.source from hT ▸ hz).2
  have hc : ContDiffOn ℝ 1 (χ ∘ v) T := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).comp (hv.mono hTsub)
      (fun z hz ↦ by simpa only [χ, extChartAt_source, Set.mem_preimage] using hchart hz))
  have hd : ContinuousOn (fderivWithin ℝ (χ ∘ v) closedStrip) T := by
    refine (hc.continuousOn_fderivWithin (uniqueDiffOn_closedStrip.inter hU) le_rfl).congr ?_
    intro z hz
    exact (fderivWithin_inter (hU.mem_nhds hz.2)).symm
  have hm := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hxT (hval.mono hTsub) ((hv.continuousOn.mono hTsub) x hxT)
  have hmv : Tendsto (fun q : ℕ × R2 ↦ χ (f q.1 q.2))
      (atTop ×ˢ 𝓝[T] x) (𝓝 (χ (v x))) :=
    (continuousAt_extChartAt' hp).tendsto.comp hm
  have hmd := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hxT ((hj p).mono (show T ⊆ S ∩ v ⁻¹' χ.source from hT.le)) (hd x hxT)
  have hz : Tendsto (Prod.snd : ℕ × R2 → R2) (atTop ×ˢ 𝓝[T] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  let G := centralChartJetDensity D p
  let Q : Set ((R2 × E) × (R2 →L[ℝ] E)) := (univ ×ˢ χ.target) ×ˢ univ
  have hQ : IsOpen Q := (isOpen_univ.prod (isOpen_extChartAt_target p)).prod isOpen_univ
  have hxQ : ((x,χ (v x)),fderivWithin ℝ (χ ∘ v) closedStrip x) ∈ Q :=
    ⟨⟨mem_univ _,χ.map_source hp⟩,mem_univ _⟩
  let B := G ((x,χ (v x)),fderivWithin ℝ (χ ∘ v) closedStrip x)
  have ht := ((continuousOn_centralChartJetDensity (D := D) hω p).continuousAt
    (hQ.mem_nhds hxQ)).tendsto.comp ((hz.prodMk_nhds hmv).prodMk_nhds hmd)
  have hIncl : 𝓝[S ∩ openStrip] x ≤ 𝓝[T] x := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hxT.2)] with z hz hzU
    exact ⟨hz.1.1,hzU⟩
  have hInc := prod_mono_right (atTop : Filter ℕ) hIncl
  refine ⟨B, (ht.mono_left hInc).congr' ?_,?_⟩
  · have hOpen : ∀ᶠ q : ℕ × R2 in atTop ×ˢ 𝓝[S ∩ openStrip] x, q.2 ∈ openStrip :=
      tendsto_snd.eventually (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)
    filter_upwards [hOpen, (hm.mono_left hInc).eventually
      ((isOpen_extChartAt_source p).mem_nhds hp)] with q hq hqχ
    have hN : closedStrip ∈ 𝓝 q.2 := Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
      (fun _ hz' ↦ Ioo_subset_Icc_self hz')
    change G ((q.2,χ (f q.1 q.2)),fderivWithin ℝ (χ ∘ f q.1) closedStrip q.2) =
      continuationLimitDensity D (f q.1) q.2
    rw [fderivWithin_of_mem_nhds hN]
    exact centralChartJetDensity_eq_intrinsic p
      (((hf q.1).contMDiffAt hN).mdifferentiableAt one_ne_zero) hqχ
  · intro hxO
    have hN : closedStrip ∈ 𝓝 x := Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hxO)
      (fun _ hz' ↦ Ioo_subset_Icc_self hz')
    dsimp only [B]
    rw [fderivWithin_of_mem_nhds hN]
    exact centralChartJetDensity_eq_intrinsic p
      ((hv.contMDiffAt (inter_mem hN (hV.mem_nhds hx.2))).mdifferentiableAt one_ne_zero) hp

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The nonautonomous density formula instantiated with the fixed endpoint
coincides with the autonomous strip's native density on a represented map. -/
theorem continuationLimitDensity_ofStripData_eq
    (P : StripData form) (m : C(ChordInterval × ChordInterval, M)) (q : R2) :
    continuationLimitDensity (ContinuationData.ofStripData P) (stripMap m) q =
      stripDensity P m q := by
  rw [continuationLimitDensity_eq_native, stripDensity, stripTimeDerivative]
  rfl

/-- On a compact closed-strip window off the punctures, convergence of
values and first within jets gives convergence of the exact native
translated continuation mass to the actual autonomous limit energy. -/
theorem shifted_autonomous_window_mass_tendsto
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {A : Set ℝ} (hExact : D.ExactOnStripData P A)
    {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hv : ContMDiffOn IR I 1 v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (a n) (u n).map)) v atTop (closedStrip ∩ V))
    (hj : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source))
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip ∩ V)
    (hA : ∀ᶠ n in atTop, ∀ q ∈ W ∩ openStrip, q.1 + a n ∈ A) :
    Tendsto (fun n ↦ continuationNativeWindowMass u W n (a n)) atTop
      (𝓝 (∫ q in W, continuationLimitDensity (ContinuationData.ofStripData P) v q)) := by
  classical
  let S := closedStrip ∩ V
  let m (n : ℕ) := compactStripShift (a n) (u n).map
  let f (n : ℕ) := stripMap (m n)
  let e (n : ℕ) := continuationLimitDensity (ContinuationData.ofStripData P) (f n)
  let eLim := continuationLimitDensity (ContinuationData.ofStripData P) v
  have hf (n : ℕ) : ContMDiffOn IR I 1 (f n) closedStrip :=
    ((u n).compactStripShift_smooth (a n)).of_le (by simp)
  have hJoint (x : R2) (hx : x ∈ S) :=
    window_density_joint (D := ContinuationData.ofStripData P) hω hV hf hv hval hj hx
  have hp (x : R2) (hx : x ∈ S) (hxO : x ∈ openStrip) :
      Tendsto (fun n ↦ e n x) atTop (𝓝 (eLim x)) := by
    obtain ⟨B,hB,hEq⟩ := hJoint x hx
    have hc : Tendsto (fun n : ℕ ↦ (n,x)) atTop (atTop ×ˢ 𝓝[S ∩ openStrip] x) :=
      tendsto_id.prodMk (tendsto_const_nhdsWithin ⟨hx,hxO⟩)
    rw [hEq hxO] at hB
    exact hB.comp hc
  have hLocal (x : W) : ∃ r > 0, ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ q ∈ (S ∩ openStrip) ∩ ball x.1 r, ‖e n q‖ ≤ B := by
    obtain ⟨b,hb,_⟩ := hJoint x (hWS x.2)
    obtain ⟨N,hN,T,hT,ht⟩ := eventually_prod_iff.1 (hb.eventually (ball_mem_nhds b zero_lt_one))
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhdsWithin_iff.1 hT
    refine ⟨r,hr,1 + ‖b‖,hN.mono fun n hn q hq ↦ ?_⟩
    have h₁ : ‖e n q - b‖ ≤ 1 :=
      (by simpa only [Metric.mem_ball, dist_eq_norm] using ht hn (hBall ⟨hq.2,hq.1⟩) :
        ‖e n q - b‖ < 1).le
    calc
      ‖e n q‖ = ‖(e n q - b) + b‖ := by rw [sub_add_cancel]
      _ ≤ ‖e n q - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ 1 + ‖b‖ := by linarith
  choose r hr b hb using hLocal
  obtain ⟨t,ht⟩ := hW.elim_finite_subcover (fun q : W ↦ ball q.1 (r q))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.2 ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  obtain ⟨B,hB,hTb⟩ := exists_nonneg_ge_of_finset t b
  have hBound : ∀ᶠ n in atTop, ∀ᵐ q ∂volume.restrict W, ‖e n q‖ ≤ B := by
    filter_upwards [(Finset.eventually_all t).2 (fun q _ ↦ hb q)] with n hn
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)]
      with q hqO hqW
    obtain ⟨z,hz,hzq⟩ := mem_iUnion₂.1 (ht hqW)
    exact (hn z hz q ⟨⟨hWS hqW,hqO hqW⟩,hzq⟩).trans (hTb _ hz)
  have hShiftInt (n : ℕ) : IntegrableOn
      (fun q ↦ continuationDensity D (u n).map (q + (a n,0))) W :=
    ((continuationShift_measurePreserving (a n)).integrableOn_image
      (Homeomorph.addRight (a n,0)).measurableEmbedding).1
      ((continuationDensity_integrable_closed (u n)).mono_set
        (shiftedContinuationWindow_subset_closedStrip _ (fun q hq ↦ (hWS hq).1)))
  have hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (e n) (volume.restrict W) := by
    filter_upwards [hA] with n hn
    apply (hShiftInt n).aestronglyMeasurable.congr
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
    exact ((continuationLimitDensity_ofStripData_eq P (m n) q).trans
      ((u n).compactStripShift_density_onEnd hExact (a n) q (hqO hqW)
        (hn q ⟨hqW,hqO hqW⟩))).symm
  have hlim : ∀ᵐ q ∂volume.restrict W, Tendsto (fun n ↦ e n q) atTop (𝓝 (eLim q)) := by
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
    exact hp q (hWS hqW) (hqO hqW)
  let _ : IsFiniteMeasure ((volume : Measure R2).restrict W) := ⟨by
    simp only [Measure.restrict_apply_univ]
    exact hW.measure_lt_top⟩
  have hInt : Integrable (fun _ : R2 ↦ B) (volume.restrict W) := integrable_const B
  have hM := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) hMeas hBound hInt hlim
  have heMass (n : ℕ) : (∫ q in W, e n q) = ∫ q in W, stripDensity P (m n) q :=
    integral_congr_ae (Eventually.of_forall (continuationLimitDensity_ofStripData_eq P (m n)))
  exact hM.congr' <| (eventually_shifted_autonomous_tail_mass u hExact a hW.measurableSet
    (fun q hq ↦ (hWS hq).1) hA).mono fun n hn ↦ (heMass n).trans hn

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The exact complex end-window jets of the native escape theorem, read back
in the real source. The chosen subsequence is supplied by its caller. -/
private theorem escaped_autonomous_complex_jets_read_real
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    (Z : Finset R2) (v : ℂ → M)
    (hv : ContMDiffOn IC I ∞ v (complexStrip ∩ L ⁻¹' (Z : Set R2)ᶜ))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ shiftedComplexMap (u n) (a n)) v atTop
      (complexStrip ∩ L ⁻¹' (Z : Set R2)ᶜ))
    (hj : ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ shiftedComplexMap (u n) (a n)) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' (Z : Set R2)ᶜ) ∩ v ⁻¹' (extChartAt I p).source)) :
    ContMDiffOn IR I 1 (v ∘ Complex.equivRealProdCLM.symm) (closedStrip \ (Z : Set R2)) ∧
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (compactStripShift (a n) (u n).map))
      (v ∘ Complex.equivRealProdCLM.symm) atTop (closedStrip \ (Z : Set R2)) ∧
    ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v ∘ Complex.equivRealProdCLM.symm) closedStrip) atTop
      ((closedStrip \ (Z : Set R2)) ∩ (v ∘ Complex.equivRealProdCLM.symm) ⁻¹' (extChartAt I p).source) := by
  let L' := Complex.equivRealProdCLM.symm
  let S := closedStrip \ (Z : Set R2)
  let Sc := complexStrip ∩ L ⁻¹' (Z : Set R2)ᶜ
  let f (n : ℕ) := stripMap (compactStripShift (a n) (u n).map)
  let vR := v ∘ L'
  have hMap : MapsTo L' S Sc := by
    intro q hq
    refine ⟨?_,?_⟩
    · change (L' q).im ∈ Icc (0 : ℝ) 1
      have hqS : q.2 ∈ Icc (0 : ℝ) 1 := hq.1
      simpa only [L', Complex.equivRealProdCLM_symm_apply_im] using hqS
    · change L (L' q) ∉ (Z : Set R2)
      simpa only [L', ContinuousLinearEquiv.apply_symm_apply] using hq.2
  have hL' : ContMDiff IR IC ∞ L' := Complex.equivRealProdCLM.symm.contDiff.contMDiff
  have hSm : ContMDiffOn IR I 1 vR S := (hv.comp hL'.contMDiffOn hMap).of_le (by simp)
  have he (n : ℕ) : shiftedComplexMap (u n) (a n) ∘ L' = f n := by
    funext q
    simp only [shiftedComplexMap, L', comp_apply, ContinuousLinearEquiv.apply_symm_apply, f]
  have hRVal := hval.comp L' hMap hL'.continuous.continuousOn
  simp only [he] at hRVal
  refine ⟨hSm,hRVal,?_⟩
  intro p
  let χ := extChartAt I p
  let W := S ∩ vR ⁻¹' χ.source
  have hWS : W ⊆ closedStrip := fun _ hq ↦ hq.1.1
  have hPre : L ⁻¹' W = Sc ∩ v ⁻¹' χ.source := by
    ext z
    simp only [W,S,Sc,vR,L',mem_preimage, Set.mem_sdiff, mem_inter_iff, mem_compl_iff,
      comp_apply,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hχv : (χ ∘ vR) ∘ L = χ ∘ v := by
    funext z
    simp only [vR,L',comp_apply,ContinuousLinearEquiv.symm_apply_apply]
  have hjet : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 ((χ ∘ f n) ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ 1 ((χ ∘ vR) ∘ L) complexStrip) atTop (L ⁻¹' W) := by
    rw [hχv,hPre]
    simpa only [χ,f,shiftedComplexMap,comp_assoc] using hj p 1
  let L₁ := continuousMultilinearCurryFin1 ℝ R2 E
  have heq (g : R2 → E) (q : R2) (hq : q ∈ W) :
      L₁ (iteratedFDerivWithin ℝ 1 g closedStrip q) = fderivWithin ℝ g closedStrip q := by
    apply ContinuousLinearMap.ext
    intro z
    simp [L₁, iteratedFDerivWithin_one_apply (uniqueDiffOn_closedStrip q (hWS hq))]
  exact ((L₁.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
    (real_strip_jets_of_complex hWS 1 hjet)).congr
      (fun n q hq ↦ heq (χ ∘ f n) q hq)).congr_right (fun q hq ↦ heq (χ ∘ vR) q hq)


/-- The native complex-chart jet conclusion of the exact-end escape theorem
implies actual shifted mass convergence on any compact closed-strip window
avoiding the retained punctures. Both edges can be included. -/
theorem shifted_autonomous_complex_window_mass_tendsto
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {A : Set ℝ} (hExact : D.ExactOnStripData P A)
    (Z : Finset R2) (v : ℂ → M)
    (hv : ContMDiffOn IC I ∞ v (complexStrip ∩ L ⁻¹' (Z : Set R2)ᶜ))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ shiftedComplexMap (u n) (a n)) v atTop
      (complexStrip ∩ L ⁻¹' (Z : Set R2)ᶜ))
    (hj : ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ shiftedComplexMap (u n) (a n)) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' (Z : Set R2)ᶜ) ∩ v ⁻¹' (extChartAt I p).source))
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip \ (Z : Set R2))
    (hA : ∀ᶠ n in atTop, ∀ q ∈ W ∩ openStrip, q.1 + a n ∈ A) :
    Tendsto (fun n ↦ continuationNativeWindowMass u W n (a n)) atTop
      (𝓝 (∫ q in W, continuationLimitDensity (ContinuationData.ofStripData P)
        (v ∘ Complex.equivRealProdCLM.symm) q)) := by
  obtain ⟨hRSm,hRVal,hRJet⟩ := escaped_autonomous_complex_jets_read_real u a Z v hv hval hj
  exact shifted_autonomous_window_mass_tendsto hω u a hExact
    Z.finite_toSet.isClosed.isOpen_compl hRSm hRVal hRJet hW hWS hA

/-- In the unpunctured case, positive limsup of the original shifted mass
on any compact window forces positive finite total energy of the actual
autonomous limit map. No complete strip witness, end chords, or artificial
extensions of the sequence in the autonomous equation are used. -/
theorem unpunctured_autonomous_limit_pos_energy_of_window_limsup
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {A : Set ℝ} (hExact : D.ExactOnStripData P A)
    {v : R2 → M} (hv : ContMDiffOn IR I 1 v closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (a n) (u n).map)) v atTop closedStrip)
    (hj : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      (closedStrip ∩ v ⁻¹' (extChartAt I p).source))
    (hAt : ∀ q ∈ openStrip, ∀ᶠ n in atTop, q.1 + a n ∈ A)
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip)
    (hA : ∀ᶠ n in atTop, ∀ q ∈ W ∩ openStrip, q.1 + a n ∈ A)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (hPos : 0 < limsup (fun n ↦ ENNReal.ofReal (continuationNativeWindowMass u W n (a n))) atTop) :
    IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P) v) closedStrip ∧
    0 < ∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P) v q := by
  let m (n : ℕ) := compactStripShift (a n) (u n).map
  let f (n : ℕ) := stripMap (m n)
  let e (n : ℕ) := continuationLimitDensity (ContinuationData.ofStripData P) (f n)
  let eLim := continuationLimitDensity (ContinuationData.ofStripData P) v
  have hf (n : ℕ) : ContMDiffOn IR I 1 (f n) closedStrip :=
    ((u n).compactStripShift_smooth (a n)).of_le (by simp)
  have hv' : ContMDiffOn IR I 1 v (closedStrip ∩ univ) := by simpa only [inter_univ] using hv
  have hval' : TendstoLocallyUniformlyOn f v atTop (closedStrip ∩ univ) := by
    simpa only [inter_univ] using hval
  have hj' (p : M) : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ f n) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ univ) ∩ v ⁻¹' (extChartAt I p).source) := by simpa only [inter_univ] using hj p
  have hClose : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have heq : ∀ᵐ q ∂volume.restrict closedStrip,
      Tendsto (fun n ↦ continuationDensity D (u n).map (q + (a n,0))) atTop (𝓝 (eLim q)) := by
    refine (ae_restrict_iff' hClose).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) subset_rfl] with q hq hqS
    have hqO := hq hqS
    have hq' : q ∈ closedStrip ∩ univ := ⟨hqS,mem_univ _⟩
    obtain ⟨b,hb,hbEq⟩ := window_density_joint (D := ContinuationData.ofStripData P)
      hω isOpen_univ hf hv' hval' hj' hq'
    have hc : Tendsto (fun n : ℕ ↦ (n,q)) atTop
        (atTop ×ˢ 𝓝[(closedStrip ∩ univ) ∩ openStrip] q) :=
      tendsto_id.prodMk (tendsto_const_nhdsWithin ⟨hq',hqO⟩)
    rw [hbEq hqO] at hb
    refine (hb.comp hc).congr' ((hAt q hqO).mono fun n hn ↦ ?_)
    exact (continuationLimitDensity_ofStripData_eq P (m n) q).trans
      ((u n).compactStripShift_density_onEnd hExact (a n) q hqO hn)
  have hePos : 0 ≤ᵐ[volume.restrict closedStrip] eLim := by
    refine (ae_restrict_iff' hClose).2 ?_
    filter_upwards [(ae_restrict_iff' hClose).1 heq,
      closedStrip_ae_le_openStrip (S := closedStrip) subset_rfl] with q hq hqO hqS
    exact ge_of_tendsto (hq hqS) (Eventually.of_forall fun n ↦ (u n).density_nonneg (by
      have hh : q.2 ∈ Ioo (0 : ℝ) 1 := hqO hqS
      change q.2 + 0 ∈ Ioo (0 : ℝ) 1
      simpa only [add_zero] using hh))
  have hi := (shiftedContinuationWindow_limit_fatou u a hClose subset_rfl heq hB).1
  have hm := shifted_autonomous_window_mass_tendsto hω u a hExact isOpen_univ hv' hval' hj' hW
    (fun q hq ↦ ⟨hWS hq,mem_univ _⟩) hA
  have hmLim := (ENNReal.tendsto_ofReal hm).limsup_eq
  have hSmallPos : 0 < ∫ q in W, eLim q := by
    rw [hmLim] at hPos
    exact ENNReal.ofReal_pos.mp hPos
  exact ⟨hi,hSmallPos.trans_le (setIntegral_mono_set hi hePos (Eventually.of_forall hWS))⟩

/-- The no-puncture positive-energy conclusion consumes the native exact-end
complex-strip convergence directly; it proves energy of the limiting map,
not the existence of a separate complete strip. -/
theorem unpunctured_autonomous_complex_limit_pos_energy_of_window_limsup
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {A : Set ℝ} (hExact : D.ExactOnStripData P A)
    (v : ℂ → M) (hv : ContMDiffOn IC I ∞ v complexStrip)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ shiftedComplexMap (u n) (a n)) v atTop complexStrip)
    (hj : ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ shiftedComplexMap (u n) (a n)) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
      (complexStrip ∩ v ⁻¹' (extChartAt I p).source))
    (hAt : ∀ q ∈ openStrip, ∀ᶠ n in atTop, q.1 + a n ∈ A)
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip)
    (hA : ∀ᶠ n in atTop, ∀ q ∈ W ∩ openStrip, q.1 + a n ∈ A)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (hPos : 0 < limsup (fun n ↦ ENNReal.ofReal (continuationNativeWindowMass u W n (a n))) atTop) :
    IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm)) closedStrip ∧
    0 < ∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm) q := by
  obtain ⟨hRSm,hRVal,hRJet⟩ := escaped_autonomous_complex_jets_read_real u a ∅ v
    (by simpa only [Finset.coe_empty, compl_empty, preimage_univ, inter_univ] using hv)
    (by simpa only [Finset.coe_empty, compl_empty, preimage_univ, inter_univ] using hval)
    (fun p k ↦ by simpa only [Finset.coe_empty, compl_empty, preimage_univ, inter_univ] using hj p k)
  simp only [Finset.coe_empty, sdiff_empty] at hRSm hRVal hRJet
  exact unpunctured_autonomous_limit_pos_energy_of_window_limsup hω u a hExact
    hRSm hRVal hRJet hAt hW hWS hA hB hPos

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_autonomous_window_mass_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_autonomous_window_mass_tendsto

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_autonomous_complex_window_mass_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_autonomous_complex_window_mass_tendsto

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.unpunctured_autonomous_limit_pos_energy_of_window_limsup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.unpunctured_autonomous_limit_pos_energy_of_window_limsup

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.unpunctured_autonomous_complex_limit_pos_energy_of_window_limsup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.unpunctured_autonomous_complex_limit_pos_energy_of_window_limsup
