module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.Equation
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.LocalReading
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts

/-! The density of a central limit uses the original smooth two-form and
the original fixed continuation Hamiltonian. First chart jets read back
the native density at unchanged interior source points. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- The literal original continuation energy density for a limiting map;
this definition does not impose an equation or substitute an endpoint. -/
def continuationLimitDensity (D : ContinuationData form) (v : R2 → M) (z : R2) : ℝ :=
  form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v z

theorem continuationLimitDensity_eq_native (D : ContinuationData form) (v : R2 → M) (z : R2) :
    continuationLimitDensity D v z =
      form.eval₂ (v z) (mfderiv IR I v z (1,0))
        (mfderiv IR I v z (0,1) -
          form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)) := by
  rw [continuationLimitDensity, SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq,stdComplexLineImag_eq]

variable [FiniteDimensional ℝ E]
  {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Canonical first chart jets recover the original physical continuation
density of the same sequence, at every unchanged interior source point. -/
theorem continuation_density_of_pointwise_first_jet (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {v : R2 → M} {z : R2} (hz : z ∈ Floer.openStrip)
    (hv : MDifferentiableAt IR I v z)
    (hval : Tendsto (fun n ↦ stripMap (u n).map z) atTop (𝓝 (v z)))
    (hj : Tendsto (fun n ↦ fderiv ℝ (extChartAt I (v z) ∘ stripMap (u n).map) z)
      atTop (𝓝 (fderiv ℝ (extChartAt I (v z) ∘ v) z))) :
    Tendsto (fun n ↦ continuationDensity D (u n).map z) atTop
      (𝓝 (continuationLimitDensity D v z)) := by
  let f : ℕ → R2 → M := fun n ↦ stripMap (u n).map
  let K : R2 → M → ℝ := fun w x ↦ D.hamiltonian (w,x)
  have hn : (Floer.closedStrip : Set R2) ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hL (a : R2) := tendsto_tangent_of_chart_derivatives (u := f) (x := z)
    (Eventually.of_forall fun n ↦ ((u n).smooth.contMDiffAt hn).mdifferentiableAt (by simp))
    hv hval hj a
  have hXt : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) := by
    have hc : ContMDiff ((IR).prod I) 𝓘(ℝ) 1 (Function.uncurry K) :=
      D.hamiltonian.contMDiff.of_le (by simp)
    exact (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hc).continuous
  have hXs : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) := by
    have h : Continuous (fun p : R2 × M ↦ (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I M)) :=
      (Bundle.Trivialization.continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp continuous_snd
    simpa only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply] using h
  have hP (a : R2) :
      Tendsto (fun n ↦ (⟨f n z, form.perturbedMFDeriv (fun _ _ ↦ 0) K (f n) z a⟩ :
        TangentBundle I M)) atTop
        (𝓝 ⟨v z, form.perturbedMFDeriv (fun _ _ ↦ 0) K v z a⟩) := by
    rw [SmoothTwoForm.perturbedMFDeriv_apply]
    exact form.tendsto_perturbedMFDeriv (u := f) (z := fun _ ↦ z) tendsto_const_nhds
      hL hXs.continuousAt hXt.continuousAt a
  have h := (form.isSmoothForm.of_le (by simp)).tendsto_apply hval
    (v := fun n ↦ ![form.perturbedMFDeriv (fun _ _ ↦ 0) K (f n) z (1,0),
      form.perturbedMFDeriv (fun _ _ ↦ 0) K (f n) z (0,1)])
    (v₀ := ![form.perturbedMFDeriv (fun _ _ ↦ 0) K v z (1,0),
      form.perturbedMFDeriv (fun _ _ ↦ 0) K v z (0,1)])
    (fun j ↦ by fin_cases j <;> exact hP _)
  have hDensity : Tendsto (fun n ↦ form.floerEnergyDensity (fun _ _ ↦ 0) K (f n) z)
      atTop (𝓝 (continuationLimitDensity D v z)) := by
    simpa only [continuationLimitDensity, SmoothTwoForm.floerEnergyDensity_def,
      SmoothBundleForm.eval₂_apply, stdComplexLineReal_eq,stdComplexLineImag_eq,K] using h
  exact hDensity.congr' (Eventually.of_forall fun n ↦
    (continuation_density_eq_intrinsic D (u n).map z).symm)

section LocallyUniform

variable [I.Boundaryless]

/-- Coordinate evaluation of the original physical density, used only inside the proof. -/
private def centralChartJetDensity (D : ContinuationData form) (a : M)
    (p : (R2 × E) × (R2 →L[ℝ] E)) : ℝ :=
  ContinuousAlternatingMap.flatL ℝ E ℝ
    (RoughForm.inChartAt (form : RoughForm I M ℝ 2) a p.1.2)
    (p.2 (1, 0))
    (p.2 (0, 1) - form.hamiltonianVectorFieldInChartAt a
      (fun z x ↦ D.hamiltonian (z, x)) p.1)


omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The chart jet formula equals the intrinsic perturbed density for any differentiable
map; the equation is not needed for this identity. -/
private theorem centralChartJetDensity_eq_intrinsic
    (a : M) {w : R2 → M} {z : R2}
    (hw : MDifferentiableAt 𝓘(ℝ, R2) I w z)
    (hchart : w z ∈ (extChartAt I a).source) :
    centralChartJetDensity D a
        ((z, extChartAt I a (w z)), fderiv ℝ (extChartAt I a ∘ w) z) =
      form.floerEnergyDensity (fun _ _ ↦ 0) (fun q x ↦ D.hamiltonian (q, x)) w z := by
  let T := trivializationAt E (TangentSpace I) a
  have hb : w z ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hchart
  have hzero (p : R2 × E) :
      form.hamiltonianVectorFieldInChartAt a (fun _ _ ↦ 0) p = 0 := by
    rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
    simp
  have hs := form.continuousLinearMapAt_perturbedMFDeriv_apply
    (Ks := fun _ _ ↦ 0) (Kt := fun q x ↦ D.hamiltonian (q, x)) hw hchart (1, 0)
  have ht := form.continuousLinearMapAt_perturbedMFDeriv_apply
    (Ks := fun _ _ ↦ 0) (Kt := fun q x ↦ D.hamiltonian (q, x)) hw hchart (0, 1)
  simp only [zero_smul, one_smul, sub_zero, hzero] at hs ht
  have hS := TangentBundle.symmL_trivializationAt (I := I) (𝕜 := ℝ) (x₀ := a)
    (by simpa only [extChartAt_source] using hchart)
  rw [centralChartJetDensity, ContinuousAlternatingMap.flatL_apply_apply,
    RoughForm.inChartAt_apply, (extChartAt I a).left_inv hchart,
    ← hS, ← hs, ← ht, SmoothTwoForm.floerEnergyDensity_def, SmoothBundleForm.eval₂_apply]
  congr 1
  funext i
  fin_cases i
  · change T.symmL ℝ (w z) (T.continuousLinearMapAt ℝ (w z)
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun q x ↦ D.hamiltonian (q, x)) w z (1, 0))) = _
    exact Trivialization.symmL_continuousLinearMapAt T hb _
  · change T.symmL ℝ (w z) (T.continuousLinearMapAt ℝ (w z)
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun q x ↦ D.hamiltonian (q, x)) w z (0, 1))) = _
    exact Trivialization.symmL_continuousLinearMapAt T hb _

omit [I.Boundaryless] in
private theorem continuousOn_centralChartJetDensity
    (hω : form.IsNondegenerate) (a : M) :
    ContinuousOn (centralChartJetDensity D a)
      ((univ ×ˢ (extChartAt I a).target) ×ˢ univ) := by
  have hX : ContinuousOn
      (form.hamiltonianVectorFieldInChartAt a (fun z x ↦ D.hamiltonian (z, x)))
      (univ ×ˢ (extChartAt I a).target) := by
    simpa using
      (JainFirst.Unconditional.Extraction.SmallEnergy.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiff form hω
        (n := 1) (by simp) (D.hamiltonian.contMDiff.of_le (by simp)) a).continuousOn
  have hform : ContinuousOn
      (fun p : (R2 × E) × (R2 →L[ℝ] E) ↦ ContinuousAlternatingMap.flatL ℝ E ℝ
        (RoughForm.inChartAt (form : RoughForm I M ℝ 2) a p.1.2))
      ((univ ×ˢ (extChartAt I a).target) ×ˢ univ) :=
    (ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.comp_continuousOn
    ((form.isSmoothForm.continuousOn_inChartAt a).comp continuousOn_fst.snd
      (fun _ hp ↦ hp.1.2))
  exact (hform.clm_apply (continuousOn_snd.clm_apply continuousOn_const)).clm_apply
    ((continuousOn_snd.clm_apply continuousOn_const).sub
      (hX.comp continuousOn_fst (fun _ hp ↦ hp.1)))


/-- Same-sequence locally uniform original-density convergence on the
interior. The canonical chart may vary with the evaluation point; only
the original fixed K and the given values and first jets are used. -/
theorem continuation_density_locally_uniform_of_chartC1 (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {v : R2 → M} {Ω : Set R2} (hΩ : IsOpen Ω) (hΩS : Ω ⊆ Floer.openStrip)
    (hv : ContMDiffOn IR I 1 v Ω)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop Ω)
    (hj : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderiv ℝ (extChartAt I p ∘ stripMap (u n).map))
      (fderiv ℝ (extChartAt I p ∘ v)) atTop
      (Ω ∩ v ⁻¹' (extChartAt I p).source)) :
    TendstoLocallyUniformlyOn (fun n ↦ continuationDensity D (u n).map)
      (continuationLimitDensity D v) atTop Ω := by
  let f : ℕ → R2 → M := fun n ↦ stripMap (u n).map
  let K : R2 → M → ℝ := fun w x ↦ D.hamiltonian (w,x)
  have hXt : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) := by
    have hc : ContMDiff ((IR).prod I) 𝓘(ℝ) 1 (Function.uncurry K) :=
      D.hamiltonian.contMDiff.of_le (by simp)
    exact (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hc).continuous
  have hXs : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) := by
    have h : Continuous (fun p : R2 × M ↦ (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I M)) :=
      (Bundle.Trivialization.continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp continuous_snd
    simpa only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply] using h
  have hDensity : ContinuousOn (continuationLimitDensity D v) Ω :=
    form.continuousOn_floerEnergyDensity hΩ hv hXs.continuousOn hXt.continuousOn
  rw [hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hDensity]
  intro x hx
  let p := v x
  let χ := extChartAt I p
  let U := Ω ∩ v ⁻¹' χ.source
  have hU : IsOpen U := hv.continuousOn.isOpen_inter_preimage hΩ (isOpen_extChartAt_source p)
  have hxU : x ∈ U := ⟨hx,mem_extChartAt_source p⟩
  have hc : ContDiffOn ℝ 1 (χ ∘ v) U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).comp (hv.mono inter_subset_left)
      (fun z hz ↦ by simpa only [χ,extChartAt_source,Set.mem_preimage] using hz.2))
  have hd : ContinuousOn (fderiv ℝ (χ ∘ v)) U :=
    hc.continuousOn_fderiv_of_isOpen hU le_rfl
  have hm : Tendsto (fun q : ℕ × R2 ↦ f q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (v x)) :=
    (hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hv.continuousOn).1 hval x hx
  have hmv : Tendsto (fun q : ℕ × R2 ↦ χ (f q.1 q.2)) (atTop ×ˢ 𝓝 x) (𝓝 (χ (v x))) :=
    (continuousAt_extChartAt' (mem_extChartAt_source p)).tendsto.comp hm
  have hmd : Tendsto (fun q : ℕ × R2 ↦ fderiv ℝ (χ ∘ f q.1) q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (fderiv ℝ (χ ∘ v) x)) :=
    (hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hd).1 (hj p) x hxU
  have hz : Tendsto (Prod.snd : ℕ × R2 → R2) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  let G := centralChartJetDensity D p
  let S : Set ((R2 × E) × (R2 →L[ℝ] E)) := (univ ×ˢ χ.target) ×ˢ univ
  have hS : IsOpen S := (isOpen_univ.prod (isOpen_extChartAt_target p)).prod isOpen_univ
  have hxS : ((x,χ (v x)),fderiv ℝ (χ ∘ v) x) ∈ S :=
    ⟨⟨mem_univ _,χ.map_source (mem_extChartAt_source p)⟩,mem_univ _⟩
  have ht := ((continuousOn_centralChartJetDensity (D := D) hω p).continuousAt
    (hS.mem_nhds hxS)).tendsto.comp ((hz.prodMk_nhds hmv).prodMk_nhds hmd)
  have hLimit : G ((x,χ (v x)),fderiv ℝ (χ ∘ v) x) = continuationLimitDensity D v x :=
    centralChartJetDensity_eq_intrinsic p ((hv.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
      (mem_extChartAt_source p)
  dsimp only [G] at hLimit
  rw [hLimit] at ht
  apply ht.congr'
  filter_upwards [hz.eventually (hΩ.mem_nhds hx),
    hm.eventually ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source (I := I) p))] with q hq hqχ
  have hN : Floer.closedStrip ∈ 𝓝 q.2 :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds (hΩS hq))
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  exact (centralChartJetDensity_eq_intrinsic p
    (((u q.1).smooth.contMDiffAt hN).mdifferentiableAt (by simp)) hqχ).trans
      (continuation_density_eq_intrinsic D (u q.1).map q.2).symm

end LocallyUniform

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuationLimitDensity_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuationLimitDensity_eq_native

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_density_of_pointwise_first_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_density_of_pointwise_first_jet

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_density_locally_uniform_of_chartC1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_density_locally_uniform_of_chartC1
