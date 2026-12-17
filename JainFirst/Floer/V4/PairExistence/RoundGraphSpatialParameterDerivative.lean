module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFamilyCoefficients
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip

/-! The actual zero-displacement parameter derivative in the native tube frame. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E Λ : Type} [Fintype V] [Fintype E] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "pair" => StripData (I := Iₛ) (M := P) σ
local notation "dom" => roundGraphSpatialCoefficientDomain G φ u
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "planes" => roundGraphSpatialPlanes G φ u T
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ}

/-- Differentiation in the Banach parameter holds the true spatial tube and
height field fixed. The derivative applies only to the actual target tangent
operator on the center transverse velocity. -/
theorem fderiv_roundGraphSpatialZerothResidual_parameter
    (S : JainFirst.NativeInterface.V2.SpatialStripTube (sphereProductModel (Dart E))
      (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (A : Λ → pair) (rParam : Λ) (hJ : JointStripComplexSmooth (fun param ↦ (A param).complexStructure))
    (hHeight : ∀ param, chordVectorField (A param) =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (w : Point) (hw : w ∈ openStrip) (hq : (χ w, 0) ∈ dom) (a : Λ) :
    let y := S.tube (w, 0)
    let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, 0)) w (0, 1) -
      chordVectorField (A rParam) w.2 y
    fderiv ℝ (fun param ↦ roundGraphSpatialZerothResidual G φ u (A param).complexStructure
      (roundGraphSpatialJetAt G φ u T w, 0)) rParam a =
      S.tube_frame w 0 (mem_ball_self S.radius_pos)
        (fderiv ℝ (fun param ↦ (show Fibre from (A param).complexStructure.tangentEndomorphism (w.2, y) v)) rParam a) := by
  let y := S.tube (w, 0)
  let v := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, (0 : Fibre))) w (0, 1) -
    chordVectorField (A rParam) w.2 y
  let b : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, (0 : Fibre))) w (1, 0)
  let frame : Fibre ≃L[ℝ] Fibre := S.tube_frame w 0 (mem_ball_self S.radius_pos)
  let q : Jets × Fibre := (roundGraphSpatialJetAt G φ u T w, 0)
  let F (param : Λ) := roundGraphSpatialZerothResidual G φ u (A param).complexStructure q
  let C (param : Λ) : Fibre := (A param).complexStructure.tangentEndomorphism (w.2, y) v
  change fderiv ℝ F rParam a = frame (fderiv ℝ C rParam a)
  have hd : IsOpen (roundGraphSpatialPrimary (E := E) ⁻¹' dom) :=
    (isOpen_roundGraphSpatialCoefficientDomain G φ u).preimage
      (contDiff_roundGraphSpatialPrimary (n := ∞)).continuous
  have hmem : (rParam, q) ∈ (univ ×ˢ (roundGraphSpatialPrimary (E := E) ⁻¹' dom) :
      Set (Λ × (Jets × Fibre))) := ⟨mem_univ _, hq⟩
  have hF := (contDiffOn_roundGraphSpatialZerothResidual_family G φ u _ hJ).contDiffAt
    ((isOpen_univ.prod hd).mem_nhds hmem)
  have hparam : ContDiffAt ℝ ∞ (fun param : Λ ↦ (param, q)) rParam :=
    contDiffAt_id.prodMk contDiffAt_const
  have hf : DifferentiableAt ℝ F rParam := by
    have hDiff := (hF.comp rParam hparam).differentiableAt (by simp)
    simpa only [F, Function.comp_def] using hDiff
  have heq : F = fun param ↦ frame (b + C param) := by
    funext param
    change roundGraphSpatialZerothResidual G φ u (A param).complexStructure
      (roundGraphSpatialJetAt G φ u T w, 0) = _
    rw [roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube (A param) (hHeight param)
      w hw 0 (mem_ball_self S.radius_pos) hq, SpatialStripTube.pairZerothResidualInFrame,
      dite_eq_left (mem_ball_self S.radius_pos)]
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

end JainFirst.Floer.V4
