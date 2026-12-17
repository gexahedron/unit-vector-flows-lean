module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.WeightedAt
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactAmbientCompanion
public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedResidual
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelTests
public import JainFirst.Analysis.FiniteCoefficientExtension
public import JainFirst.Native.NativeRelativeAmbientAction
import all JainFirst.Native.NativeRelativeAmbientAction
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelTests
import all JainFirst.NativeInterface.V2.Strips

/-!
# Package JC (c1): the smooth final-frame ambient action (agent `ijc`)

Re-typing of `exists_cobordismFixedBoundary_smoothAmbientAction`
(`Pairwise/CobordismFixedBoundarySmoothAmbientAction.lean:81`) to the final frame. The companion family of a constant
ambient direction (`exists_nativeAmbientCompanion_of_compactSupport`, as is) is built through the **original** datum
`A₀` (its Hamiltonian, its Cayley coefficient `C₀` about `J`, a physical compact support `K`), and then moved to the
final frame (`chordFinalFrameData`, jointly smooth by `jointStripComplexSmooth_finalFrame`, zero Hamiltonian). The
supported zeroth residual of the final-frame strip `u` in that family gives a smooth representative on the closed
strip of the conjugated framed operator

`R z = χ (y z) • nativeCompatibleAmbientAction … (y z).2 (C₀ (y z)) (e_z ∂ₜu) (F⁻¹ ∘ e_z⁻¹)`,

`y z = (z.2, chordFlow A₀ 1 z.2 (u z))` the physical point and `e_z` the final-frame transport.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 75000

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance finalAmbientFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finalAmbientFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance finalAmbientJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance finalAmbientJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

local notation "Time" => (ℝ × M)
local notation "End" => (E →L[ℝ] E)
local notation "AmbientEnd" => (W →L[ℝ] W)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I
local instance finalAmbientDirectionSpace : FiniteDimensional ℝ AmbientEnd :=
  ContinuousLinearMap.finiteDimensional

variable {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

include C in
/-- **Package JC (c1).** The conjugated framed ambient action of a zero-Hamiltonian final-frame strip has a smooth
representative on the closed strip (copy of `exists_cobordismFixedBoundary_smoothAmbientAction` with the final-frame
companion family). -/
theorem exists_finalFrame_smoothAmbientAction
    (hω : form.IsSymplectic)
    (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ x, (hω.isNondegenerate.symplecticFormAt x).Compatible (J.almostComplexStructureAt x))
    (normalize : W → M) {U : Set W} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (A₀ : StripData form)
    (C₀ : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      (hω.isNondegenerate.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ (I.prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : M ↦ EndAt x) q.2 (C₀ q)))
    (hBase : ∀ q : Time, A₀.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from J.toEndomorphism q.2) (C₀ q))
    (χ : ℝ × W → ℝ) (hχ : ContDiff ℝ ∞ χ)
    {K : Set Time} (hK : IsCompact K) (hOff : ∀ q ∉ K, χ (q.1,i q.2) = 0) :
    ∃ R : Point → AmbientEnd →L[ℝ] E, ContDiffOn ℝ ∞ R closedStrip ∧
      ∀ z ∈ openStrip,
        R z = χ (z.2, i (chordFlow A₀ 1 z.2 (stripMap u.map z))) •
          nativeCompatibleAmbientAction form J i normalize (chordFlow A₀ 1 z.2 (stripMap u.map z))
            (show End from C₀ (z.2, chordFlow A₀ 1 z.2 (stripMap u.map z)))
            (finalTransport hω A₀ (z.2, stripMap u.map z)
              (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt))
            ((F.frame (stripParameter z.1, chordParameter z.2)).symm.toContinuousLinearMap.comp
              (finalTransport hω A₀ (z.2, stripMap u.map z)).symm.toContinuousLinearMap) := by
  let hform := hω.isNondegenerate
  apply exists_smoothOperator_extension_of_smooth_readings
  intro b
  obtain ⟨Bc,d,hBH,hB,-,hDeriv⟩ :=
    exists_nativeAmbientCompanion_of_compactSupport form hform J i normalize hU i.contMDiff hN
      hdom hleft hJ A₀ C₀ hC₀ hSmooth₀ hBase χ hχ hK hOff b
  let Bf (a : ℝ) : StripData form := chordFinalFrameData (Bc a) hω
  have hBf : JointStripComplexSmooth (fun a ↦ (Bf a).complexStructure) :=
    jointStripComplexSmooth_finalFrame hω A₀ Bc hBH hB
  let D := C.supportedParameterizedZerothResidual Bf
  let O : Set (ℝ × (Jets × E)) := univ ×ˢ (C.U ×ˢ ball (0 : E) C.S.radius)
  have hO : IsOpen O := isOpen_univ.prod (C.U_open.prod isOpen_ball)
  have hD : ContDiffOn ℝ ∞ D O := (C.supportedParameterizedCoefficients_smooth Bf hBf).2
  let jet (z : Point) : Jets × E := (C.background z,0)
  have hMem (z : Point) : (0,jet z) ∈ O :=
    ⟨mem_univ _,C.background_mem (subset_closure (mem_range_self z)),mem_ball_self C.S.radius_pos⟩
  let f (z : Point) := fderiv ℝ D (0,jet z) (d,0)
  refine ⟨f,?_,?_⟩
  · have hFeatures := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
    have hJets := hFeatures.fderivWithin (m := ∞) fixedBoundaryCokernel_uniqueDiff (by simp)
    have hBG : ContDiffOn ℝ ∞ (fun w : Point ↦ C.background w) closedStrip :=
      (hFeatures.prodMk hJets).congr C.background_exact
    have hj : ContDiffOn ℝ ∞ (fun z : Point ↦ ((0 : ℝ),jet z)) closedStrip :=
      contDiffOn_const.prodMk (hBG.prodMk contDiffOn_const)
    exact ((hD.fderiv_of_isOpen hO (by simp)).comp hj (fun z _ ↦ hMem z)).clm_apply contDiffOn_const
  · intro z hz
    have hf : DifferentiableAt ℝ D (0,jet z) :=
      (hD.contDiffAt (hO.mem_nhds (hMem z))).differentiableAt (by simp)
    have htr : HasFDerivAt (fun b : ℝ ↦ (b,jet z))
        (ContinuousLinearMap.inl ℝ ℝ (Jets × E)) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) 0).prodMk (hasFDerivAt_const (jet z) 0)
    have hderiv := DFunLike.congr_fun (hf.hasFDerivAt.comp 0 htr).fderiv d
    change fderiv ℝ (fun b ↦ D (b,jet z)) 0 d = f z at hderiv
    let q : Time := (z.2,stripMap u.map z)
    let y : Time := physicalPoint A₀ q
    let e : E ≃L[ℝ] E := finalTransport hω A₀ q
    let v : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt
    let s : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds
    let frame : E →L[ℝ] E :=
      (F.frame (stripParameter z.1,chordParameter z.2)).symm.toContinuousLinearMap
    let Jp (b : ℝ) : End := (Bf b).complexStructure.tangentEndomorphism q
    let readP (b : ℝ) : End := (Bc b).complexStructure.tangentEndomorphism y
    have hPhys : (fun b ↦ D (b,jet z)) = fun b ↦ frame (s + Jp b v) := by
      funext a
      have hZeroB : ∀ t x, (Bf a).hamiltonian (t,x) = 0 := fun _ _ ↦ rfl
      rw [show D (a,jet z) = C.supportedParameterizedZerothResidual Bf (a,C.background z,0) from rfl,
        CobordismFixedBoundarySpatialSectionData.supportedParameterizedZerothResidual_eq_physical u C Bf a
          hZeroB hz]
      have ht : stripTimeDerivative (Bf a) u.map z = v := by
        rw [stripTimeDerivative, funext (hZeroB z.2), SmoothTwoForm.hamiltonianVectorField_const,
          Pi.zero_apply, sub_zero]
      unfold stripResidual
      rw [ht]
      rfl
    obtain ⟨hDiff,hRead⟩ := hDeriv y
    have hJp : HasFDerivAt Jp ((conjugateCLM e).comp (fderiv ℝ readP 0)) 0 :=
      ((conjugateCLM e).hasFDerivAt.comp 0 hDiff.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun a ↦ finalFrame_tangentEndomorphism_eq_conj hω (hBH a) q)
    have he := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp 0 hJp
    have hF := frame.hasFDerivAt.comp 0 (he.const_add s)
    have hF' : HasFDerivAt (fun b ↦ frame (s + Jp b v))
        (frame.comp ((ContinuousLinearMap.apply ℝ E v).comp
          ((conjugateCLM e).comp (fderiv ℝ readP 0)))) 0 := hF
    have hh := DFunLike.congr_fun hF'.fderiv d
    rw [← hderiv,hPhys,hh]
    change frame (e.symm (fderiv ℝ readP 0 d (e v))) =
      (χ (y.1,i y.2) • nativeCompatibleAmbientAction form J i normalize y.2
        (show End from C₀ y) (e v) (frame.comp e.symm.toContinuousLinearMap)) b
    change fderiv ℝ readP 0 d = _ at hRead
    rw [hRead]
    simp only [nativeCompatibleAmbientAction, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_apply, map_smul, ContinuousLinearEquiv.coe_coe]

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres
