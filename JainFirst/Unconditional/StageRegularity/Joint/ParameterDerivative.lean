module

public import JainFirst.Unconditional.StageRegularity.Joint.Coefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip

/-!
# The parameter derivative of the mixed zeroth residual (package F)

Mixed-stage port of `RoundGraphSpatialParameterDerivative.lean`: differentiation in the Banach
parameter holds the actual spatial tube of the compatible core and the height field of the axes
fixed; it falls only on the actual target tangent operator applied to the centre's transverse
velocity, read in the tube frame at zero displacement.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D

/-- Differentiation in the Banach parameter of the mixed zeroth residual at the true jet and zero
displacement: the tube and the height field are held fixed, and the derivative is the tube frame
of the parameter derivative of the actual tangent operator on the centre's transverse velocity
`∂ₜ(centre) − X_H`. -/
theorem fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (u.straightened axes)) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (A : Λ → StripData σ) (rParam : Λ)
    (hJ : JointStripComplexSmooth (fun param ↦ (A param).complexStructure))
    (hHeight : ∀ param, chordVectorField (A param) =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes))
    (w : Point) (hw : w ∈ Floer.openStrip)
    (hq : (mixedStageCompatibleCoreSpatialFeatureMap G axes u T w, 0) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) (a : Λ) :
    let y := S.tube (w, 0)
    let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField (A rParam) w.2 y
    fderiv ℝ (fun param ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes u
        (A param).complexStructure (mixedStageCompatibleCoreSpatialJetAt G axes u T w, 0)) rParam a =
      S.tube_frame w 0 (mem_ball_self S.radius_pos)
        (fderiv ℝ (fun param ↦ (show Fibre from
          (A param).complexStructure.tangentEndomorphism (w.2, y) v)) rParam a) := by
  let y := S.tube (w, 0)
  let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, (0 : Fibre))) w (0, 1) -
    chordVectorField (A rParam) w.2 y
  let b : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, (0 : Fibre))) w (1, 0)
  let frame : Fibre ≃L[ℝ] Fibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  let q : Jets × Fibre := (mixedStageCompatibleCoreSpatialJetAt G axes u T w, 0)
  let F (param : Λ) := mixedStageCompatibleCoreSpatialZerothResidual G φ axes u
    (A param).complexStructure q
  let C (param : Λ) : Fibre := (A param).complexStructure.tangentEndomorphism (w.2, y) v
  change fderiv ℝ F rParam a = frame (fderiv ℝ C rParam a)
  have hd : IsOpen (roundGraphSpatialPrimary (E := E) ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) :=
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u).preimage
      (contDiff_roundGraphSpatialPrimary (n := ∞)).continuous
  have hmem : (rParam, q) ∈ (univ ×ˢ (roundGraphSpatialPrimary (E := E) ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) :
      Set (Λ × (Jets × Fibre))) := ⟨mem_univ _, hq⟩
  have hF := (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual_family G φ axes u _ hJ).contDiffAt
    ((isOpen_univ.prod hd).mem_nhds hmem)
  have hparam : ContDiffAt ℝ ∞ (fun param : Λ ↦ (param, q)) rParam :=
    contDiffAt_id.prodMk contDiffAt_const
  have hf : DifferentiableAt ℝ F rParam := by
    have hDiff := (hF.comp rParam hparam).differentiableAt (by simp)
    simpa only [F, Function.comp_def] using hDiff
  have heq : F = fun param ↦ frame (b + C param) := by
    funext param
    change mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A param).complexStructure
      (mixedStageCompatibleCoreSpatialJetAt G axes u T w, 0) = _
    rw [mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes u T S hTube (A param)
      (hHeight param) w hw 0 (mem_ball_self S.radius_pos) hq,
      SpatialStripTube.pairZerothResidualInFrame, dite_eq_left (mem_ball_self S.radius_pos)]
    have hh := (hHeight param).trans (hHeight rParam).symm
    change frame (b + (show Fibre from (A param).complexStructure.tangentEndomorphism (w.2, y)
      (mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, (0 : Fibre))) w (0, 1) -
        chordVectorField (A param) w.2 y))) = _
    rw [hh]
  have hrecover : C = fun param ↦ frame.symm (F param) - b := by
    funext param
    rw [heq]
    simp [add_comm b]
  have hc : DifferentiableAt ℝ C rParam := by
    rw [hrecover]
    exact (frame.symm.differentiableAt.comp rParam hf).sub_const b
  have hD := frame.toContinuousLinearMap.hasFDerivAt.comp rParam (hc.hasFDerivAt.const_add b)
  rw [heq]
  exact DFunLike.congr_fun hD.fderiv a

/-- The parameter derivative for the height-stage family: every datum has the literal
Hamiltonian of the reference `mixedStageRoundData axes`, so the height field is that of the
axes. -/
theorem fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter_of_hamiltonian
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened axes))
    {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := Pt) δ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (A : Λ → StripData σ) (rParam : Λ)
    (hJ : JointStripComplexSmooth (fun param ↦ (A param).complexStructure))
    (hH : ∀ param, (A param).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (w : Point) (hw : w ∈ Floer.openStrip)
    (hq : (mixedStageCompatibleCoreSpatialFeatureMap G axes u T w, 0) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u) (a : Λ) :
    let y := S.tube (w, 0)
    let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField (A rParam) w.2 y
    fderiv ℝ (fun param ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ axes u
        (A param).complexStructure (mixedStageCompatibleCoreSpatialJetAt G axes u T w, 0)) rParam a =
      S.tube_frame w 0 (mem_ball_self S.radius_pos)
        (fderiv ℝ (fun param ↦ (show Fibre from
          (A param).complexStructure.tangentEndomorphism (w.2, y) v)) rParam a) :=
  fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter G φ axes u T S hTube A rParam hJ
    (fun param ↦ mixedStageCompatibleCore_chordVectorField axes (hH param)) w hw hq a

end JainFirst.Unconditional.StageRegularity
