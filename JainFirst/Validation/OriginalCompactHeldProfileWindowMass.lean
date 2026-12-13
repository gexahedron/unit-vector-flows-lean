module

public import JainFirst.Unconditional.MovingHomotopyLevels.Mass
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients
public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.PhysicalFamily
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Topology.VectorBundle.Trivialization
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Translated mass for varying compact homotopy data

Use the held physical profile, shifted coefficients, both rails and the same
finite set of punctures. No second choice of solution, profile or subsequence
is made. The interior density has a finite chart limit up to each rail; only
the two planar-null rails are omitted in the integral.
-/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  Pairwise.NativeRelativeContinuation MovingHomotopyLevels
  ContinuationChordEnds ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The two converging scalar parameters are the member and source shift
in the exact local coefficient presentation; neither has to stabilize. -/
private theorem compactFamily_window_density_joint
    (hω : form.IsNondegenerate) (F : SmoothFamily form)
    {a b : ℕ → ℝ} {α β : ℝ} (ha : Tendsto a atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 β))
    {f : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hf : ∀ n, ContMDiffOn IR I 1 (f n) closedStrip)
    (hv : ContMDiffOn IR I 1 v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn f v atTop (closedStrip ∩ V))
    (hj : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ f n) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source))
    {x : R2} (hx : x ∈ closedStrip ∩ V) :
    ∃ B : ℝ, Tendsto (fun q : ℕ × R2 ↦ continuationLimitDensity
        ((sourceShiftSmoothFamily F (b q.1)).data (a q.1)) (f q.1) q.2)
      (atTop ×ˢ 𝓝[(closedStrip ∩ V) ∩ openStrip] x) (𝓝 B) ∧
      (x ∈ openStrip → B = continuationLimitDensity
        ((sourceShiftSmoothFamily F β).data α) v x) := by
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
  have hmd := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hxT ((hj p).mono (show T ⊆ S ∩ v ⁻¹' χ.source from hT.le)) (hd x hxT)
  have hz : Tendsto (Prod.snd : ℕ × R2 → R2) (atTop ×ˢ 𝓝[T] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hIncl : 𝓝[S ∩ openStrip] x ≤ 𝓝[T] x := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hxT.2)] with z hz hzU
    exact ⟨hz.1.1,hzU⟩
  have hInc := prod_mono_right (atTop : Filter ℕ) hIncl
  let μ : Filter (ℕ × R2) := atTop ×ˢ 𝓝[S ∩ openStrip] x
  let T₀ := trivializationAt E (TangentSpace I) (v x)
  have hx₀ : v x ∈ T₀.baseSet := mem_chart_source H (v x)
  let m (q : ℕ × R2) := f q.1 q.2
  have hm' : Tendsto m μ (𝓝 (v x)) := hm.mono_left hInc
  let L (d : R2) : TangentSpace I (v x) :=
    T₀.symmL ℝ (v x) (fderivWithin ℝ (χ ∘ v) closedStrip x d)
  let Lₙ (q : ℕ × R2) (d : R2) : TangentSpace I (m q) := mfderiv IR I (f q.1) q.2 d
  have hN (y : R2) (hy : y ∈ openStrip) : closedStrip ∈ 𝓝 y :=
    Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hy)
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hread (g : R2 → M) (y : R2) (hy : y ∈ openStrip)
      (hg : MDifferentiableAt IR I g y) (ht : g y ∈ T₀.baseSet) (d : R2) :
      T₀.continuousLinearMapAt ℝ (g y) (mfderiv IR I g y d) =
        fderivWithin ℝ (χ ∘ g) closedStrip y d := by
    rw [fderivWithin_of_mem_nhds (hN y hy), TangentBundle.continuousLinearMapAt_trivializationAt ht]
    have hchain := mfderiv_comp y (mdifferentiableAt_extChartAt ht) hg
    rw [mfderiv_eq_fderiv] at hchain
    exact (DFunLike.congr_fun hchain d).symm
  have hL (d : R2) : Tendsto (fun q ↦ (⟨m q, Lₙ q d⟩ : TangentBundle I M))
      μ (𝓝 ⟨v x,L d⟩) := by
    refine (T₀.tendsto_mk_nhds_mk_iff ℝ hx₀).2 ⟨hm',?_⟩
    dsimp only [L]
    rw [Trivialization.continuousLinearMapAt_symmL (R := ℝ) T₀ hx₀]
    refine (((ContinuousLinearMap.apply ℝ E d).continuous.tendsto _).comp
      (hmd.mono_left hInc)).congr' ?_
    have hOpen : ∀ᶠ q : ℕ × R2 in μ, q.2 ∈ openStrip :=
      tendsto_snd.eventually (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)
    filter_upwards [hOpen,hm'.eventually (T₀.open_baseSet.mem_nhds hx₀)] with q hq hqT
    exact (hread (f q.1) q.2 hq
      (((hf q.1).contMDiffAt (hN q.2 hq)).mdifferentiableAt one_ne_zero) hqT d).symm
  let D₀ := (sourceShiftSmoothFamily F β).data α
  let Dₙ (n : ℕ) := (sourceShiftSmoothFamily F (b n)).data (a n)
  let X₀ := form.hamiltonianVectorField (fun y ↦ D₀.hamiltonian (x,y)) (v x)
  let Xₙ (q : ℕ × R2) := form.hamiltonianVectorField (fun y ↦ (Dₙ q.1).hamiltonian (q.2,y)) (m q)
  have hX : Tendsto (fun q ↦ (⟨m q, Xₙ q⟩ : TangentBundle I M)) μ (𝓝 ⟨v x,X₀⟩) := by
    have hn : Tendsto (Prod.fst : ℕ × R2 → ℕ) μ atTop := tendsto_fst
    have hz' : Tendsto (Prod.snd : ℕ × R2 → R2) μ (𝓝 x) := hz.mono_left hInc
    have harg : Tendsto (fun q : ℕ × R2 ↦ ((a q.1,(q.2.1 + b q.1,q.2.2)),m q))
        μ (𝓝 ((α,(x.1+β,x.2)),v x)) :=
      ((ha.comp hn).prodMk_nhds
        ((((continuous_fst.tendsto x).comp hz').add (hb.comp hn)).prodMk_nhds
          ((continuous_snd.tendsto x).comp hz'))).prodMk_nhds hm'
    exact ((physicalFamily_vectorField_smooth hω F).continuous.tendsto _).comp harg
  have hdiff : Tendsto (fun q ↦ (⟨m q, Lₙ q (0,1) - Xₙ q⟩ : TangentBundle I M))
      μ (𝓝 ⟨v x,L (0,1) - X₀⟩) := by
    refine (T₀.tendsto_mk_nhds_mk_iff ℝ hx₀).2 ⟨hm',?_⟩
    simp only [map_sub]
    exact ((T₀.tendsto_mk_nhds_mk_iff ℝ hx₀).1 (hL (0,1))).2.sub
      ((T₀.tendsto_mk_nhds_mk_iff ℝ hx₀).1 hX).2
  refine ⟨form.eval₂ (v x) (L (1,0)) (L (0,1) - X₀), ?_, ?_⟩
  · have h := (form.isSmoothForm.of_le (by simp)).tendsto_apply hm'
      (v := fun q ↦ ![Lₙ q (1,0), Lₙ q (0,1) - Xₙ q])
      (v₀ := ![L (1,0), L (0,1) - X₀])
      (fun j ↦ by
        fin_cases j
        · exact hL (1,0)
        · exact hdiff)
    simpa only [continuationLimitDensity_eq_native, SmoothBundleForm.eval₂_apply,
      Lₙ, m, Xₙ, Dₙ] using h
  · intro hxO
    have hvx := (hv.contMDiffAt (inter_mem (hN x hxO) (hV.mem_nhds hx.2))).mdifferentiableAt one_ne_zero
    have hLx (d : R2) : L d = mfderiv IR I v x d := by
      dsimp only [L]
      rw [← hread v x hxO hvx hx₀ d]
      exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) T₀ hx₀ _
    simp only [continuationLimitDensity_eq_native,hLx,X₀,D₀]

/-- Local translated mass along the **given** sequence and its given clocks.
The same compact window may meet either physical rail; no convergence is
asserted at the exceptional points. The held target is not reselected. -/
theorem compact_profile_window_mass (hω : form.IsNondegenerate)
    {D : ℕ → ContinuationData form} {low high K : Set M} {x y : ℕ → C(ChordInterval,M)}
    (u : ∀ n, ContinuationStrip (D n) (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {δ B : ℝ} {σ : ℕ → ℕ} {s : ℕ → ℝ} {D' : ContinuationData form}
    {Z : Finset R2} {v : R2 → M}
    (h : MovingHomotopyLevels.Profile (low := fun _ _ ↦ low) (U := high)
      u K δ B σ s D' (fun _ ↦ low) Z v)
    (hc : CoefficientLimit (D ∘ σ) s D')
    {W : Set R2} (hW : IsCompact W) (hWS : W ⊆ closedStrip \ (Z : Set R2)) :
    Tendsto (fun n ↦ ∫ q in W, continuationDensity (D (σ n)) (u (σ n)).map (q + (s n,0))) atTop
      (𝓝 (∫ q in W, continuationLimitDensity D' v q)) := by
  classical
  obtain ⟨_,_,hval,⟨hs₀,hj₀⟩,_⟩ := h
  let V := (Z : Set R2)ᶜ
  let S := closedStrip ∩ V
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl
  let f := MovingHomotopyLevels.maps (D := D) (low := fun _ _ ↦ low) (U := high) u σ s
  have hf (n : ℕ) : ContMDiffOn IR I 1 (f n) closedStrip :=
    ((u (σ n)).compactStripShift_smooth (s n)).of_le (by simp)
  have hv : ContMDiffOn IR I 1 v (closedStrip ∩ V) := hs₀.of_le (by simp)
  have hj (p : M) : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ f n) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source) := by
    let T := continuousMultilinearCurryFin1 ℝ R2 E
    have heq (g : R2 → E) (q : R2) (hq : q ∈ closedStrip) :
        T (iteratedFDerivWithin ℝ 1 g closedStrip q) = fderivWithin ℝ g closedStrip q := by
      apply ContinuousLinearMap.ext
      intro z
      simp [T,iteratedFDerivWithin_one_apply (uniqueDiffOn_closedStrip q hq)]
    exact ((T.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hj₀ p 1)).congr
      (fun n q hq ↦ heq _ q hq.1.1)).congr_right (fun q hq ↦ heq _ q hq.1.1)
  obtain ⟨F,a,b,α,β,ha,hb,hA,h'⟩ := hc
  have heq : D' = (sourceShiftSmoothFamily F β).data α :=
    data_eq_of_agreesAt (fun z ↦ (h' z).trans (shifted_agrees F β α z).symm)
  rw [heq]
  let Dₙ (n : ℕ) := (sourceShiftSmoothFamily F (b n)).data (a n)
  let e (n : ℕ) := continuationLimitDensity (Dₙ n) (f n)
  let eLim := continuationLimitDensity ((sourceShiftSmoothFamily F β).data α) v
  have hJoint (z : R2) (hz : z ∈ S) :=
    compactFamily_window_density_joint hω F ha hb hV hf hv hval hj hz
  have hAgree : ∀ᶠ n in atTop, ∀ q ∈ W ∩ openStrip,
      AgreesAt (D (σ n)) (Dₙ n) (q+(s n,0)) q := by
    filter_upwards [hA W hW] with n hn q hq
    exact (hn q hq.1).trans (shifted_agrees F (b n) (a n) q).symm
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
  obtain ⟨B,_,hTb⟩ := exists_nonneg_ge_of_finset t b
  have hBound : ∀ᶠ n in atTop, ∀ᵐ q ∂volume.restrict W, ‖e n q‖ ≤ B := by
    filter_upwards [(Finset.eventually_all t).2 (fun q _ ↦ hb q)] with n hn
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)]
      with q hqO hqW
    obtain ⟨z,hz,hzq⟩ := mem_iUnion₂.1 (ht hqW)
    exact (hn z hz q ⟨⟨hWS hqW,hqO hqW⟩,hzq⟩).trans (hTb _ hz)
  have hShiftInt (n : ℕ) : IntegrableOn
      (fun q ↦ continuationDensity (D (σ n)) (u (σ n)).map (q + (s n,0))) W :=
    ((continuationShift_measurePreserving (s n)).integrableOn_image
      (Homeomorph.addRight (s n,0)).measurableEmbedding).1
      ((continuationDensity_integrable_closed (u (σ n))).mono_set
        (shiftedContinuationWindow_subset_closedStrip _ (fun q hq ↦ (hWS hq).1)))
  have hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (e n) (volume.restrict W) := by
    filter_upwards [hAgree] with n hn
    apply (hShiftInt n).aestronglyMeasurable.congr
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
    exact (on_window (u (σ n)) (s n) (hqO hqW) (hn q ⟨hqW,hqO hqW⟩)).symm
  have hlim : ∀ᵐ q ∂volume.restrict W, Tendsto (fun n ↦ e n q) atTop (𝓝 (eLim q)) := by
    refine (ae_restrict_iff' hW.measurableSet).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
    exact hp q (hWS hqW) (hqO hqW)
  let _ : IsFiniteMeasure ((volume : Measure R2).restrict W) := ⟨by
    simp only [Measure.restrict_apply_univ]
    exact hW.measure_lt_top⟩
  have hInt : Integrable (fun _ : R2 ↦ B) (volume.restrict W) := integrable_const B
  have hM := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) hMeas hBound hInt hlim
  refine hM.congr' (hAgree.mono fun n hn ↦ integral_congr_ae ?_)
  refine (ae_restrict_iff' hW.measurableSet).2 ?_
  filter_upwards [closedStrip_ae_le_openStrip (fun q hq ↦ (hWS hq).1)] with q hqO hqW
  exact on_window (u (σ n)) (s n) (hqO hqW) (hn q ⟨hqW,hqO hqW⟩)

end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.compact_profile_window_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.compact_profile_window_mass
