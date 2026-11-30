module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeHilbertPair
public import JainFirst.Native.NativeRelativeAmbientAction
import all JainFirst.Native.NativeRelativeAmbientAction
public import JainFirst.Native.NativeAmbientCompanionDerivative
public import JainFirst.Analysis.FiniteCoefficientExtension
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialJetRegularity
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.Strip

/-! The literal ambient coefficient of the selected relative Hilbert family. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {U : Set (Dart E → UnitSphere)}
  (A : RoundGraphRelativeHilbertPair G φ X Y U) (a₀ : HilbertParameters)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "hσ" => (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D))
local notation "J₀" => potentialProductStructure D
local notation "i" => sphereProductInclusion D
local notation "ν" => sphereProductNormalize D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "End" => (Fibre →L[ℝ] Fibre)
local notation "AmbientEnd" => (Ambient →L[ℝ] Ambient)
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ planes)

def roundGraphAmbientParameterAction (w : Point) : AmbientEnd →L[ℝ] Fibre :=
  let y := S.tube (w, 0)
  let θ := OpenPartialHomeomorph.univBall (0 : HilbertParameters) A.radius
  let C : End := nativeRelativeHilbertCoefficient F J₀ i ν A.support A.cutoff (θ a₀) (w.2, y)
  let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
    chordVectorField (A.data a₀) w.2 y
  nativeCompatibleAmbientAction F J₀ i ν y C v
    (S.tube_frame w 0 (mem_ball_self S.radius_pos)).toContinuousLinearMap

/-- The compatible ambient coefficient is onto wherever the actual center
strip has nonzero Hamiltonian-adjusted transverse velocity. -/
theorem surjective_roundGraphAmbientParameterAction (w : Point)
    (hv : mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField (A.data a₀) w.2 (S.tube (w, 0)) ≠ 0) :
    Surjective (roundGraphAmbientParameterAction G φ A a₀ S w) := by
  unfold roundGraphAmbientParameterAction
  exact surjective_nativeCompatibleAmbientAction F J₀ i ν (sphereProductAmbientOpen D).isOpen
    (sphereProductInclusion_contMDiff D) (contMDiffOn_sphereProductNormalize D)
    (fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x) (sphereProductNormalize_inclusion D)
    hσ _ ((Native.Slice.Block.productStructure_compatible D).compatibleAt _)
    _ (A.coefficient (a₀, w.2, S.tube (w, 0))).1 _ hv _

/-- The true partial derivative of the Hilbert-family residual is the
ambient coefficient on its literal Hilbert dictionary, times the cutoff. -/
theorem roundGraphRelativeParameterValue_eq_ambientAction
    (a : HilbertParameters) (w : Point) :
    roundGraphRelativeParameterValue S A.data a₀ a w =
      A.cutoff (w.2, i (S.tube (w, 0))) •
        roundGraphAmbientParameterAction G φ A a₀ S w
          (smoothAmbientHilbertMap A.support
            (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : HilbertParameters) A.radius) a₀ a)
            (w.2, i (S.tube (w, 0)))) := by
  let y := S.tube (w, 0)
  let q : ℝ × Mₛ := (w.2, y)
  let v : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
    chordVectorField (A.data a₀) w.2 y
  let θ := OpenPartialHomeomorph.univBall (0 : HilbertParameters) A.radius
  let C (b : HilbertParameters) : End := nativeRelativeHilbertCoefficient F J₀ i ν A.support A.cutoff b q
  let J (b : HilbertParameters) : End := (A.data b).complexStructure.tangentEndomorphism q
  let frame : Fibre ≃L[ℝ] Fibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  obtain ⟨hJ, hD⟩ := fderiv_nativeRelativeHilbert_family F J₀ i ν hσ A.support A.cutoff A.radius A.data q
    (fun b ↦ (A.coefficient (b, q)).1)
    (fun b ↦ by simpa only [compatibleCayleyFormula] using (A.coefficient (b, q)).2) a₀ a
  change DifferentiableAt ℝ J a₀ at hJ
  have hEval := (ContinuousLinearMap.apply ℝ Fibre v).hasFDerivAt.comp a₀ hJ.hasFDerivAt
  have hE : fderiv ℝ (fun b ↦ J b v) a₀ a = fderiv ℝ J a₀ a v :=
    DFunLike.congr_fun hEval.fderiv a
  change fderiv ℝ J a₀ a = fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism y))
    (C (θ a₀)) (C (fderiv ℝ θ a₀ a)) at hD
  have hC : C (fderiv ℝ θ a₀ a) = A.cutoff (w.2, i y) •
      nativeCompatibleDirectionCLM F J₀ y
        (spatialRestrictEndomorphismCLM (I := Iₛ) i ν y
          (smoothAmbientHilbertMap A.support (fderiv ℝ θ a₀ a) (w.2, i y))) := by
    unfold C nativeRelativeHilbertCoefficient
    rw [← spatialRestrictEndomorphismCLM_apply, ← nativeCompatibleDirectionCLM_apply]
    simp only [map_smul]
    rfl
  change frame (fderiv ℝ (fun b ↦ J b v) a₀ a) = _
  rw [hE, hD, hC]
  simp [roundGraphAmbientParameterAction, nativeCompatibleAmbientAction, frame, y, θ, v, C, q]

variable (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

/-- The actual cutoff ambient action has smooth readings on the closed strip.
Each reading is obtained by differentiating a genuine compatible companion
family on the same spatial tube and with the same Hamiltonian. -/
theorem exists_roundGraphCutoffAmbientParameterAction
    (S : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ u T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (hDomain : ∀ w ∈ closedStrip, (roundGraphSpatialFeatureMap G φ u T w, 0) ∈
      roundGraphSpatialCoefficientDomain G φ u) :
    ∃ R : Point → AmbientEnd →L[ℝ] Fibre, ContDiffOn ℝ ∞ R closedStrip ∧
      EqOn R (fun w ↦ A.cutoff (w.2, i (S.tube (w, 0))) •
        roundGraphAmbientParameterAction G φ A a₀ S w) openStrip := by
  let θ := OpenPartialHomeomorph.univBall (0 : HilbertParameters) A.radius
  let C₀ (q : ℝ × Mₛ) := nativeRelativeHilbertCoefficient F J₀ i ν A.support A.cutoff (θ a₀) q
  let U₀ := sphereProductAmbientOpen D
  have hU₀ := U₀.isOpen
  have hI := sphereProductInclusion_contMDiff D
  have hN := contMDiffOn_sphereProductNormalize D
  have hDom : MapsTo i univ U₀ := fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x
  have hLeft := sphereProductNormalize_inclusion D
  have hJ (x : Mₛ) : ((hσ).symplecticFormAt x).Compatible ((J₀).almostComplexStructureAt x) :=
    (Native.Slice.Block.productStructure_compatible D).compatibleAt x
  have hBall (q : ℝ × Mₛ) : (C₀ q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2) :=
    (A.coefficient (a₀, q)).1
  have hSmooth₀ : ContMDiff ((𝓘(ℝ)).prod Iₛ) ((Iₛ).prod 𝓘(ℝ, End)) ∞
      (fun q : ℝ × Mₛ ↦ TotalSpace.mk' End
        (E := fun x ↦ TangentSpace Iₛ x →L[ℝ] TangentSpace Iₛ x) q.2 (C₀ q)) :=
    (contMDiff_nativeRelativeHilbertCoefficient F hσ J₀ i ν hU₀ hI hN hDom hLeft
      A.support A.cutoff A.smoothCutoff).comp
      ((contMDiff_const (c := θ a₀)).prodMk contMDiff_id)
  have hOff (q : ℝ × Mₛ) (hq : q.1 ∉ Icc (0 : ℝ) 1) : A.cutoff (q.1, i q.2) = 0 := by
    by_contra hn
    have h := (A.cutoff_support q).1 hn
    exact hq (Ioo_subset_Icc_self h.1.1)
  apply exists_smoothOperator_extension_of_smooth_readings
  intro B
  obtain ⟨r, hr, P, hHP, hPSmooth, hP⟩ := exists_nativeAmbientCompanionFamily F hσ J₀ i ν
    hU₀ hI hN hDom hLeft hJ (A.data a₀) C₀ hBall hSmooth₀ A.cutoff A.smoothCutoff hOff B
  obtain ⟨d, hd⟩ := surjective_fderiv_univBall (P := ℝ) hr (0 : ℝ) 1
  let L : Set (ℝ × (Jets × Fibre)) := univ ×ˢ
    (roundGraphSpatialPrimary (E := E) ⁻¹' roundGraphSpatialCoefficientDomain G φ u)
  let F' (p : ℝ × (Jets × Fibre)) :=
    roundGraphSpatialZerothResidual G φ u (P p.1).complexStructure p.2
  let jet (w : Point) : Jets × Fibre := (roundGraphSpatialJetAt G φ u T w, 0)
  have hL : IsOpen L := isOpen_univ.prod ((isOpen_roundGraphSpatialCoefficientDomain G φ u).preimage
    (contDiff_roundGraphSpatialPrimary (n := ∞)).continuous)
  have hF' : ContDiffOn ℝ ∞ F' L := contDiffOn_roundGraphSpatialZerothResidual_family G φ u _ hPSmooth
  have hLmem (w : Point) (hw : w ∈ closedStrip) : (0, jet w) ∈ L := ⟨mem_univ _, hDomain w hw⟩
  let f (w : Point) := fderiv ℝ F' (0, jet w) (d, 0)
  refine ⟨f, ?_, ?_⟩
  · have hj : ContDiffOn ℝ ∞ (fun w : Point ↦ ((0 : ℝ), jet w)) closedStrip :=
      contDiffOn_const.prodMk ((contDiffOn_roundGraphSpatialJetAt G φ u T).prodMk contDiffOn_const)
    exact ((hF'.fderiv_of_isOpen hL (by simp)).comp hj hLmem).clm_apply contDiffOn_const
  · intro w hw
    have hf : DifferentiableAt ℝ F' (0, jet w) :=
      (hF'.contDiffAt (hL.mem_nhds (hLmem w (Ioo_subset_Icc_self hw)))).differentiableAt (by simp)
    have htr : HasFDerivAt (fun b : ℝ ↦ (b, jet w)) (ContinuousLinearMap.inl ℝ ℝ (Jets × Fibre)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_const (jet w) 0)
    have hderiv := DFunLike.congr_fun (hf.hasFDerivAt.comp 0 htr).fderiv d
    change fderiv ℝ (fun b : ℝ ↦ F' (b, jet w)) 0 d = f w at hderiv
    have hHeight (b : ℝ) : chordVectorField (P b) =
        fun _ ↦ (F).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
      calc
        chordVectorField (P b) = chordVectorField (roundGraphHeightPairData G φ X Y) := by
          unfold chordVectorField
          rw [hHP b, A.sameHamiltonian a₀]
        _ = _ := roundGraphHeightPairData_vectorField G φ X Y
    rw [← hderiv]
    have hGeo := fderiv_roundGraphSpatialZerothResidual_parameter G φ u T S hTube P 0 hPSmooth
      hHeight w hw (hDomain w (Ioo_subset_Icc_self hw)) d
    let y := S.tube (w, 0)
    let q : ℝ × Mₛ := (w.2, y)
    let v : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField (A.data a₀) w.2 y
    have hv : chordVectorField (P 0) = chordVectorField (A.data a₀) := by
      unfold chordVectorField
      rw [hHP]
    change fderiv ℝ (fun b : ℝ ↦ F' (b, jet w)) 0 d =
      S.tube_frame w 0 (mem_ball_self S.radius_pos)
        (fderiv ℝ (fun b : ℝ ↦ (show Fibre from (P b).complexStructure.tangentEndomorphism q
          (mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
            chordVectorField (P 0) w.2 y))) 0 d) at hGeo
    rw [hv] at hGeo
    rw [hGeo]
    obtain ⟨hDiff, hD⟩ := fderiv_nativeAmbientCompanion_family F J₀ i ν hσ q
      (show End from C₀ q) (hBall q) A.cutoff B d hd P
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
    simp [roundGraphAmbientParameterAction, nativeCompatibleAmbientAction, frame, y, θ, v, C₀, q]

end JainFirst.Floer.V4
