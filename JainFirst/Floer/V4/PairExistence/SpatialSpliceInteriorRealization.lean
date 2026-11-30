module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.SpatialTubeCoefficientFirstJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
public import JainFirst.CompactnessG3bBootstrap
import all JainFirst.Floer.Strip

/-! Interior bootstrapping and the exact physical equation for an
actual corrected preglue state. -/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "State" => StripW1p δ planes 4

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : BoundedContinuousFunction Point Z) (U : Set Z)
  (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))


local notation "ν" => (volume.restrict openStrip : Measure Point)

omit [IsManifold I ∞ M] in
/-- Completed zeros are smooth in the interior under the actual smooth
background and almost-complex coefficient identity. -/
theorem spatialOffsetSection_zero_contDiffOn_interior (hδ : 0 ≤ δ)
    (error : StripLp (E := E) 4)
    (he : (error : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (background z,0))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hbackgroundSmooth : ContDiffOn ℝ ∞ (background : Point → Z) openStrip)
    (b : State) (hb : b ∈ T.region)
    (hsection : T.spatialOffsetSection background U hU G F hG hF error b = 0)
    (hsquare : ∀ z ∈ openStrip,
      G (background z, T.fullBoundedValue b z) * G (background z, T.fullBoundedValue b z) = -1) :
    ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) openStrip := by
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let Ω : Opens ℂ :=
    ⟨{z | (z.re, z.im) ∈ openStrip}, isOpen_Ioo.preimage Complex.continuous_im⟩
  let V : Set (ℂ × E) := (Ω : Set ℂ) ×ˢ ball 0 T.radius
  have hbg : ContDiffOn ℝ ∞ (fun z : ℂ ↦ background (z.re, z.im)) (Ω : Set ℂ) :=
    hbackgroundSmooth.comp e.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hfeatures : ContDiffOn ℝ ∞
      (fun q : ℂ × E ↦ (background (q.1.re, q.1.im), q.2)) V :=
    (hbg.comp contDiff_fst.contDiffOn (fun (q : ℂ × E) (hq : q ∈ V) ↦ hq.1)).prodMk
      contDiff_snd.contDiffOn
  have hmaps : MapsTo (fun q : ℂ × E ↦ (background (q.1.re, q.1.im), q.2))
      V (U ×ˢ ball 0 T.radius) := fun q hq ↦
    ⟨hbackground (subset_closure (mem_range_self (q.1.re, q.1.im))), hq.2⟩
  have hgraph : ∀ z ∈ (Ω : Set ℂ), (z, T.fullBoundedValue b (z.re, z.im)) ∈ V :=
    fun z hz ↦ ⟨hz, T.value_ball hb _⟩
  have hJ2 : ∀ᵐ z ∂volume.restrict (Ω : Set ℂ),
      G (background (z.re, z.im), T.fullBoundedValue b (z.re, z.im)) *
        G (background (z.re, z.im), T.fullBoundedValue b (z.re, z.im)) = -1 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact hsquare (z.re, z.im) hz
  have hweak := (T.spatialOffsetSection_zero_isWeakCauchyRiemannOn background U hU G F hG hF
    error he hδ hbackground b hb hsection).mono
      (show (Ω : Set ℂ) ⊆ complexClosedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hc : ContDiffOn ℝ ∞ (fun z : ℂ ↦ T.fullBoundedValue b (z.re, z.im)) (Ω : Set ℂ) :=
    TauCeti.contDiffOn_of_isWeakCauchyRiemannOn (p := 4) (Ω := Ω) (W := V)
      (J := fun z v ↦ G (background (z.re, z.im), v))
      (η := fun z v ↦ -F (background (z.re, z.im), v))
      (by norm_num) (Ω.isOpen.prod isOpen_ball) (hG.comp hfeatures hmaps)
      (hF.comp hfeatures hmaps).neg hgraph hJ2 hweak
  have hback : MapsTo e.symm openStrip (Ω : Set ℂ) := by
    intro w hw
    change e (e.symm w) ∈ openStrip
    simpa only [e.apply_symm_apply] using hw
  have h := hc.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn hback
  change ContDiffOn ℝ ∞ (fun w ↦ T.fullBoundedValue b (e (e.symm w))) openStrip at h
  simpa only [e.apply_symm_apply] using h


omit [IsManifold I ∞ M] in
/-- Interior smoothness turns the actual completed weak equation into its
pointwise classical equation at every interior point. -/
theorem spatialOffsetSection_zero_classicalEquation_of_contDiffOn (hδ : 0 ≤ δ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (error : StripLp (E := E) 4)
    (he : (error : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (background z,0))
    (b : State) (hb : b ∈ T.region)
    (hsection : T.spatialOffsetSection background U hU G F hG hF error b = 0)
    (hξ : ContDiffOn ℝ 1 (T.fullBoundedValue b : Point → E) openStrip) :
    ∀ z ∈ openStrip,
      fderiv ℝ (T.fullBoundedValue b : Point → E) z (1, 0) +
        G (background z, T.fullBoundedValue b z)
          (fderiv ℝ (T.fullBoundedValue b : Point → E) z (0, 1)) +
        F (background z, T.fullBoundedValue b z) = 0 := by
  have hd := T.coordinateWeakDerivative_ae_fderiv hδ b hξ
  have heq := T.spatialOffsetSection_zero_weakEquation background U hU G F hG hF
    error he hbackground b hb hsection
  have hclassical : ∀ᵐ z ∂ν,
      fderiv ℝ (T.fullBoundedValue b : Point → E) z (1, 0) +
        G (background z, T.fullBoundedValue b z)
          (fderiv ℝ (T.fullBoundedValue b : Point → E) z (0, 1)) +
        F (background z, T.fullBoundedValue b z) = 0 := by
    filter_upwards [hd, heq] with z hz he
    rwa [hz] at he
  have hfeatures : ContinuousOn (fun z ↦ (background z, T.fullBoundedValue b z)) openStrip :=
    background.continuous.continuousOn.prodMk hξ.continuousOn
  have hmaps : MapsTo (fun z ↦ (background z, T.fullBoundedValue b z))
      openStrip (U ×ˢ ball 0 T.radius) := fun z _ ↦
    ⟨hbackground (subset_closure (mem_range_self z)), T.value_ball hb _⟩
  have hdc := hξ.continuousOn_fderiv_of_isOpen (isOpen_Ioo.preimage continuous_snd) le_rfl
  exact Measure.eqOn_open_of_ae_eq hclassical (isOpen_Ioo.preimage continuous_snd)
    (((hdc.clm_apply continuousOn_const).add
      ((hG.continuousOn.comp hfeatures hmaps).clm_apply
        (hdc.clm_apply continuousOn_const))).add (hF.continuousOn.comp hfeatures hmaps))
    continuousOn_const

variable (A : PairData (form := form))

omit [FiniteDimensional ℝ E] in
private theorem frame_stripResidual_eq_pairCoefficients_of_differentiableAt
    {b : State} (hb : b ∈ T.region) {z : Point} (hz : z ∈ openStrip)
    (hξ : DifferentiableAt ℝ (T.fullBoundedValue b : Point → E) z) :
    T.frame b z (stripResidual A (T.map b) z) =
      fderiv ℝ (T.fullBoundedValue b : Point → E) z (1,0) +
        T.pairPrincipalInFrame A z (T.fullBoundedValue b z)
          (fderiv ℝ (T.fullBoundedValue b : Point → E) z (0,1)) +
        T.pairZerothResidualInFrame A z (T.fullBoundedValue b z) := by
  let ξ : Point → E := T.fullBoundedValue b
  let u := stripMap (T.map b)
  let x := ξ z
  have hx : x ∈ ball 0 T.radius := T.value_ball hb _
  have hf := T.frame_eq_tubeFrame_fullBoundedValue hb (Ioo_subset_Icc_self hz) hx
  have hmap : u =ᶠ[𝓝 z] (fun w ↦ T.tube (w,ξ w)) := by
    filter_upwards [stripClosed_mem_nhds hz] with w hw
    exact T.stripMap_eq_tube_fullBoundedValue hb hw
  have hm (a : Point) : (mfderiv 𝓘(ℝ, Point) I u z a : E) =
      mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z a +
        (T.tube_frame z x hx).symm (fderiv ℝ ξ z a) := by
    rw [hmap.mfderiv_eq]
    exact T.mfderiv_tube_composed_section hz hξ hx a
  have hu : u z = T.tube (z, x) := hmap.self_of_nhds
  let J (m : M) : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, m)
  let X (m : M) : E := form.hamiltonianVectorField (fun y ↦ A.hamiltonian (z.2, y)) m
  let F : E ≃L[ℝ] E := T.tube_frame z x hx
  let dₛ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (1, 0)
  let dₜ : E := mfderiv 𝓘(ℝ, Point) I (fun w ↦ T.tube (w, x)) z (0, 1)
  let ξₛ := fderiv ℝ ξ z (1, 0)
  let ξₜ := fderiv ℝ ξ z (0, 1)
  let uₛ : E := mfderiv 𝓘(ℝ, Point) I u z (1, 0)
  let uₜ : E := mfderiv 𝓘(ℝ, Point) I u z (0, 1)
  have hms : uₛ = dₛ + F.symm ξₛ := hm (1, 0)
  have hmt : uₜ = dₜ + F.symm ξₜ := hm (0, 1)
  change (T.frame b z : E ≃L[ℝ] E) (uₛ + J (u z) (uₜ - X (u z))) = _
  rw [hf, hms, hmt, congrArg J hu, congrArg X hu]
  change _ = ξₛ + T.pairPrincipalInFrame A z x ξₜ + T.pairZerothResidualInFrame A z x
  simp only [pairPrincipalInFrame, pairZerothResidualInFrame, dite_eq_left hx,
    ContinuousLinearMap.comp_apply]
  change F (dₛ + F.symm ξₛ + J (T.tube (z, x)) (dₜ + F.symm ξₜ - X (T.tube (z, x)))) =
    ξₛ + F (J (T.tube (z, x)) (F.symm ξₜ)) + F (dₛ + J (T.tube (z, x)) (dₜ - X (T.tube (z, x))))
  simp only [map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  abel


/-- The actual offset zero satisfies the geometric Hamiltonian
Cauchy--Riemann equation at every interior point. -/
theorem spatialOffsetSection_zero_actual_equation
    (hδ : 0 ≤ δ) (error : StripLp (E := E) 4)
    (he : (error : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (background z,0))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hbackgroundSmooth : ContDiffOn ℝ ∞ (background : Point → Z) openStrip)
    (hPhysical : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) T.radius,
      G (background z,x) = T.pairPrincipalInFrame A z x ∧
      F (background z,x) = T.pairZerothResidualInFrame A z x)
    {b : State} (hb : b ∈ T.region)
    (hsection : T.spatialOffsetSection background U hU G F hG hF error b = 0) :
    ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) openStrip ∧
      ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (T.map b)) openStrip ∧
      ∀ z ∈ openStrip, stripResidual A (T.map b) z = 0 := by
  have hBall (z : Point) : T.fullBoundedValue b z ∈ ball 0 T.radius := by
    rw [T.fullBoundedValue_apply]
    exact T.value_ball hb _
  have hSq (z : Point) (hz : z ∈ openStrip) :
      G (background z,T.fullBoundedValue b z)*G (background z,T.fullBoundedValue b z) = -1 := by
    let x := T.fullBoundedValue b z
    have hx : x ∈ ball 0 T.radius := hBall z
    rw [(hPhysical z hz x hx).1]
    simp only [pairPrincipalInFrame,dite_eq_left hx]
    apply ContinuousLinearMap.ext
    intro v
    let e := T.tube_frame z x hx
    let J := A.complexStructure.tangentEndomorphism (z.2,T.tube (z,x))
    have hJ : J.comp J = -ContinuousLinearMap.id ℝ E :=
      A.complexStructure.square_neg (z.2,T.tube (z,x))
    have hJv (w : E) : J (J w) = -w := DFunLike.congr_fun hJ w
    change e (J (e.symm (e (J (e.symm v))))) = -v
    rw [e.symm_apply_apply,hJv,map_neg,e.apply_symm_apply]
  have hξ := T.spatialOffsetSection_zero_contDiffOn_interior background U hU G F hG hF
    hδ error he hbackground hbackgroundSmooth b hb hsection hSq
  have hClass := T.spatialOffsetSection_zero_classicalEquation_of_contDiffOn background U hU G F hG hF
    hδ hbackground error he b hb hsection (hξ.of_le (by simp))
  refine ⟨hξ,?_,fun z hz ↦ ?_⟩
  · exact (T.tube_smooth.comp (contDiff_id.contDiffOn.prodMk hξ).contMDiffOn
      (fun z hz ↦ ⟨Ioo_subset_Icc_self hz,hBall z⟩)).congr
      (fun z hz ↦ T.stripMap_eq_tube_fullBoundedValue hb (Ioo_subset_Icc_self hz))
  · have hd := ((hξ z hz).contDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).differentiableAt (by simp)
    have hf := T.frame_stripResidual_eq_pairCoefficients_of_differentiableAt A hb hz hd
    have hc := hClass z hz
    rw [(hPhysical z hz _ (hBall z)).1,(hPhysical z hz _ (hBall z)).2] at hc
    apply (T.frame b z).injective
    rw [_root_.map_zero]
    exact hf.trans hc

end JainFirst.NativeInterface.V2.SpatialStripTube
