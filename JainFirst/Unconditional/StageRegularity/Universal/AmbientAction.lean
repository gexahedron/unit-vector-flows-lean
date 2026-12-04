module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Joint.ParameterDerivative
public import JainFirst.Native.NativeRelativeAmbientAction
public import JainFirst.Native.NativeAmbientCompanionDerivative
public import JainFirst.Analysis.FiniteCoefficientExtension
import all JainFirst.Native.NativeRelativeAmbientAction
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The ambient parameter action of the height-stage family (package U)

Mixed-stage port of the first-height template `RoundGraphAmbientParameterAction.lean`, for the
perturbation family `fam : HeightStagePerturbation a U` of the height stages (same fields as
`RoundGraphRelativeHilbertPair`: compact support, cutoff, radius, data, Cayley coefficient).

* `mixedStageAmbientParameterAction fam p₀ S w`: the compatible ambient action, at the tube point
  `S.tube (w, 0)`, of the family's Cayley coefficient at `p₀` on the Hamiltonian-adjusted
  transverse velocity of the tube centre, read in the tube frame;
* `surjective_mixedStageAmbientParameterAction`: it is onto wherever that velocity is nonzero
  (general `surjective_nativeCompatibleAmbientAction` with the field `fam.coefficient`);
* `mixedStageRelativeParameterValue_eq_ambientAction`: the true parameter derivative
  `roundGraphRelativeParameterValue S fam.data p₀ q w` is the cutoff times this action on the
  family's literal Hilbert dictionary (general `fderiv_nativeRelativeHilbert_family`);
* `exists_mixedStageCutoffAmbientParameterAction`: on the actual tube of a mixed compatible core,
  the cutoff action has a smooth reading on the closed strip, obtained by differentiating genuine
  compatible companion families with the same Hamiltonian (general
  `exists_nativeAmbientCompanionFamily`, `fderiv_nativeAmbientCompanion_family`; mixed
  `fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter_of_hamiltonian` of package F).
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.Slice.Block.F3
open JainFirst.Unconditional.StagePerturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D))
local notation "J₀" => potentialProductStructure D
local notation "ι" => sphereProductInclusion D
local notation "nrm" => sphereProductNormalize D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "End" => (Fibre →L[ℝ] Fibre)
local notation "AmbientEnd" => (Ambient →L[ℝ] Ambient)
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Λ" => HilbertParameters

/-- The compatible ambient action of the height-stage family at `p₀`, at the zero displacement of
a spatial tube `S`: restrict an ambient endomorphism, project to compatible Cayley directions,
differentiate the Cayley chart at the family's coefficient, apply to the Hamiltonian-adjusted
transverse velocity of the tube centre, and read in the tube frame. -/
def mixedStageAmbientParameterAction {a : D → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) (p₀ : Λ) {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube Iₛ (M := Pt) δ planes)
    (w : Point) : AmbientEnd →L[ℝ] Fibre :=
  let y := S.tube (w, 0)
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) fam.radius
  let C : End := nativeRelativeHilbertCoefficient σ J₀ ι nrm fam.support fam.cutoff (θ p₀) (w.2, y)
  let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
    chordVectorField (fam.data p₀) w.2 y
  nativeCompatibleAmbientAction σ J₀ ι nrm y C v
    (S.tube_frame w 0 (mem_ball_self S.radius_pos)).toContinuousLinearMap

/-- The compatible ambient action of the family is onto wherever the tube centre has nonzero
Hamiltonian-adjusted transverse velocity. -/
theorem surjective_mixedStageAmbientParameterAction {a : D → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) (p₀ : Λ) {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube Iₛ (M := Pt) δ planes)
    (w : Point)
    (hv : mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField (fam.data p₀) w.2 (S.tube (w, 0)) ≠ 0) :
    Surjective (mixedStageAmbientParameterAction fam p₀ S w) := by
  unfold mixedStageAmbientParameterAction
  exact surjective_nativeCompatibleAmbientAction σ J₀ ι nrm (sphereProductAmbientOpen D).isOpen
    (sphereProductInclusion_contMDiff D) (contMDiffOn_sphereProductNormalize D)
    (fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x) (sphereProductNormalize_inclusion D)
    hσ _ ((Native.Slice.Block.productStructure_compatible D).compatibleAt _)
    _ (fam.coefficient (p₀, w.2, S.tube (w, 0))).1 _ hv _

/-- The true partial derivative in the parameter of the family's tangent operator on the held-fixed
transverse velocity is the family's cutoff times the compatible ambient action on the literal
Hilbert dictionary of the family. -/
theorem mixedStageRelativeParameterValue_eq_ambientAction {a : D → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) (p₀ : Λ) {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube Iₛ (M := Pt) δ planes)
    (q : Λ) (w : Point) :
    roundGraphRelativeParameterValue S fam.data p₀ q w =
      fam.cutoff (w.2, ι (S.tube (w, 0))) •
        mixedStageAmbientParameterAction fam p₀ S w
          (smoothAmbientHilbertMap fam.support
            (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : Λ) fam.radius) p₀ q)
            (w.2, ι (S.tube (w, 0)))) := by
  let y := S.tube (w, 0)
  let qq : ℝ × Pt := (w.2, y)
  let v : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
    chordVectorField (fam.data p₀) w.2 y
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) fam.radius
  let C (b : Λ) : End := nativeRelativeHilbertCoefficient σ J₀ ι nrm fam.support fam.cutoff b qq
  let J (b : Λ) : End := (fam.data b).complexStructure.tangentEndomorphism qq
  let frame : Fibre ≃L[ℝ] Fibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  obtain ⟨hJ, hD⟩ := fderiv_nativeRelativeHilbert_family σ J₀ ι nrm hσ fam.support fam.cutoff
    fam.radius fam.data qq (fun b ↦ (fam.coefficient (b, qq)).1)
    (fun b ↦ by simpa only [compatibleCayleyFormula] using (fam.coefficient (b, qq)).2) p₀ q
  change DifferentiableAt ℝ J p₀ at hJ
  have hEval := (ContinuousLinearMap.apply ℝ Fibre v).hasFDerivAt.comp p₀ hJ.hasFDerivAt
  have hE : fderiv ℝ (fun b ↦ J b v) p₀ q = fderiv ℝ J p₀ q v :=
    DFunLike.congr_fun hEval.fderiv q
  change fderiv ℝ J p₀ q = fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism y))
    (C (θ p₀)) (C (fderiv ℝ θ p₀ q)) at hD
  have hC : C (fderiv ℝ θ p₀ q) = fam.cutoff (w.2, ι y) •
      nativeCompatibleDirectionCLM σ J₀ y
        (spatialRestrictEndomorphismCLM (I := Iₛ) ι nrm y
          (smoothAmbientHilbertMap fam.support (fderiv ℝ θ p₀ q) (w.2, ι y))) := by
    unfold C nativeRelativeHilbertCoefficient
    rw [← spatialRestrictEndomorphismCLM_apply, ← nativeCompatibleDirectionCLM_apply]
    simp only [map_smul]
    rfl
  change frame (fderiv ℝ (fun b ↦ J b v) p₀ q) = _
  rw [hE, hD, hC]
  simp [mixedStageAmbientParameterAction, nativeCompatibleAmbientAction, frame, y, θ, v, C, qq]

/-- On the actual tube of a mixed compatible core, the cutoff ambient action of the family has a
smooth reading on the closed strip. Each reading on an ambient direction is the parameter
derivative of the zeroth residual along a genuine compatible companion family with the same
Hamiltonian and the same tube. -/
theorem exists_mixedStageCutoffAmbientParameterAction (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : D → Vec3} {U : Set Pt}
    (fam : HeightStagePerturbation a U) (p₀ : Λ) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened a))
    {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ a u T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a u T)
    (hDomain : ∀ w ∈ Floer.closedStrip, (mixedStageCompatibleCoreSpatialFeatureMap G a u T w, 0) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ a u) :
    ∃ R : Point → AmbientEnd →L[ℝ] Fibre, ContDiffOn ℝ ∞ R Floer.closedStrip ∧
      EqOn R (fun w ↦ fam.cutoff (w.2, ι (S.tube (w, 0))) •
        mixedStageAmbientParameterAction fam p₀ S w) Floer.openStrip := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) fam.radius
  let C₀ (q : ℝ × Pt) := nativeRelativeHilbertCoefficient σ J₀ ι nrm fam.support fam.cutoff (θ p₀) q
  let U₀ := sphereProductAmbientOpen D
  have hU₀ := U₀.isOpen
  have hI := sphereProductInclusion_contMDiff D
  have hN := contMDiffOn_sphereProductNormalize D
  have hDom : MapsTo ι univ U₀ := fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x
  have hLeft := sphereProductNormalize_inclusion D
  have hJ (x : Pt) : ((hσ).symplecticFormAt x).Compatible ((J₀).almostComplexStructureAt x) :=
    (Native.Slice.Block.productStructure_compatible D).compatibleAt x
  have hBall (q : ℝ × Pt) : (C₀ q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2) :=
    (fam.coefficient (p₀, q)).1
  have hSmooth₀ : ContMDiff ((𝓘(ℝ)).prod Iₛ) ((Iₛ).prod 𝓘(ℝ, End)) ∞
      (fun q : ℝ × Pt ↦ TotalSpace.mk' End
        (E := fun x ↦ TangentSpace Iₛ x →L[ℝ] TangentSpace Iₛ x) q.2 (C₀ q)) :=
    (contMDiff_nativeRelativeHilbertCoefficient σ hσ J₀ ι nrm hU₀ hI hN hDom hLeft
      fam.support fam.cutoff fam.smoothCutoff).comp
      ((contMDiff_const (c := θ p₀)).prodMk contMDiff_id)
  have hOff (q : ℝ × Pt) (hq : q.1 ∉ Icc (0 : ℝ) 1) : fam.cutoff (q.1, ι q.2) = 0 := by
    by_contra hn
    have h := (fam.cutoff_support q).1 hn
    exact hq (Ioo_subset_Icc_self h.1.1)
  apply exists_smoothOperator_extension_of_smooth_readings
  intro B
  obtain ⟨r, hr, P, hHP, hPSmooth, hP⟩ := exists_nativeAmbientCompanionFamily σ hσ J₀ ι nrm
    hU₀ hI hN hDom hLeft hJ (fam.data p₀) C₀ hBall hSmooth₀ fam.cutoff fam.smoothCutoff hOff B
  obtain ⟨d, hd⟩ := surjective_fderiv_univBall (P := ℝ) hr (0 : ℝ) 1
  let L : Set (ℝ × (Jets × Fibre)) := univ ×ˢ
    (roundGraphSpatialPrimary (E := E) ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a u)
  let F' (p : ℝ × (Jets × Fibre)) :=
    mixedStageCompatibleCoreSpatialZerothResidual G φ a u (P p.1).complexStructure p.2
  let jet (w : Point) : Jets × Fibre := (mixedStageCompatibleCoreSpatialJetAt G a u T w, 0)
  have hL : IsOpen L := isOpen_univ.prod
    ((isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ a u).preimage
      (contDiff_roundGraphSpatialPrimary (n := ∞)).continuous)
  have hF' : ContDiffOn ℝ ∞ F' L :=
    contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual_family G φ a u _ hPSmooth
  have hLmem (w : Point) (hw : w ∈ Floer.closedStrip) : (0, jet w) ∈ L :=
    ⟨mem_univ _, hDomain w hw⟩
  let f (w : Point) := fderiv ℝ F' (0, jet w) (d, 0)
  refine ⟨f, ?_, ?_⟩
  · have hj : ContDiffOn ℝ ∞ (fun w : Point ↦ ((0 : ℝ), jet w)) Floer.closedStrip :=
      contDiffOn_const.prodMk
        ((contDiffOn_mixedStageCompatibleCoreSpatialJetAt G a u T).prodMk contDiffOn_const)
    exact ((hF'.fderiv_of_isOpen hL (by simp)).comp hj hLmem).clm_apply contDiffOn_const
  · intro w hw
    have hf : DifferentiableAt ℝ F' (0, jet w) :=
      (hF'.contDiffAt (hL.mem_nhds (hLmem w (Ioo_subset_Icc_self hw)))).differentiableAt (by simp)
    have htr : HasFDerivAt (fun b : ℝ ↦ (b, jet w))
        (ContinuousLinearMap.inl ℝ ℝ (Jets × Fibre)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const (jet w) 0)
    have hderiv := DFunLike.congr_fun (hf.hasFDerivAt.comp 0 htr).fderiv d
    change fderiv ℝ (fun b : ℝ ↦ F' (b, jet w)) 0 d = f w at hderiv
    rw [← hderiv]
    have hGeo := fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter_of_hamiltonian
      G φ a u T S hTube P 0 hPSmooth (fun b ↦ (hHP b).trans (fam.sameHamiltonian p₀)) w hw
      (hDomain w (Ioo_subset_Icc_self hw)) d
    let y := S.tube (w, 0)
    let q : ℝ × Pt := (w.2, y)
    let v : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField (fam.data p₀) w.2 y
    have hv : chordVectorField (P 0) = chordVectorField (fam.data p₀) := by
      unfold chordVectorField
      rw [hHP]
    change fderiv ℝ (fun b : ℝ ↦ F' (b, jet w)) 0 d =
      S.tube_frame w 0 (mem_ball_self S.radius_pos)
        (fderiv ℝ (fun b : ℝ ↦ (show Fibre from (P b).complexStructure.tangentEndomorphism q
          (mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
            chordVectorField (P 0) w.2 y))) 0 d) at hGeo
    rw [hv] at hGeo
    rw [hGeo]
    obtain ⟨hDiff, hD⟩ := fderiv_nativeAmbientCompanion_family σ J₀ ι nrm hσ q
      (show End from C₀ q) (hBall q) fam.cutoff B d hd P
      (fun b ↦ by simpa only [compatibleCayleyFormula] using (hP b q).2)
    let Jp (b : ℝ) : End := (P b).complexStructure.tangentEndomorphism q
    let frame : Fibre ≃L[ℝ] Fibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
    have hDiff' : DifferentiableAt ℝ Jp 0 := hDiff
    have hEval := (ContinuousLinearMap.apply ℝ Fibre v).hasFDerivAt.comp 0 hDiff'.hasFDerivAt
    have hE : fderiv ℝ (fun b ↦ Jp b v) 0 d = fderiv ℝ Jp 0 d v :=
      DFunLike.congr_fun hEval.fderiv d
    change fderiv ℝ Jp 0 d = _ at hD
    change frame (fderiv ℝ (fun b ↦ Jp b v) 0 d) = _
    rw [hE, hD]
    simp [mixedStageAmbientParameterAction, nativeCompatibleAmbientAction, frame, y, θ, v, C₀, q]

end JainFirst.Unconditional.StageRegularity
