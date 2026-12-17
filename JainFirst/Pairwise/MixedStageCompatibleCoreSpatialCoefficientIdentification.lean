module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialStripTube
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.Data
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Exact finite-feature and native residual comparison for mixed stages

The Gram inverse cancels this actual tube's own vertical derivative;
the horizontal feature jets are derivatives of its true own map.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option autoImplicit false
set_option maxHeartbeats 3800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq E] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Plans" => mixedStageCompatibleCoreSpatialPlanes G φ axes u T
local notation "σ" => sphereProductForm D
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes u T
local notation "F" => mixedStageCompatibleCoreSpatialAmbient G φ axes u
local notation "dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u
local notation "dι" => (mfderiv Iₛ Iₐ (sphereProductInclusion D))

variable {δ : ℝ}
variable (S : JainFirst.NativeInterface.V2.SpatialStripTube (sphereProductModel (Dart E))
  (M := Dart E → UnitSphere) δ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T))
variable (hTube : SpatialStripTube.compactTube S = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)

include hTube in
/-- The finite ambient formula is the inclusion of the actual tube. -/
theorem mixedStageCompatibleCoreSpatialAmbient_eq_tube (w : Point) (x : Fibre) :
    F (χ w, x) = sphereProductInclusion D (S.tube (w, x)) := by
  have h := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes u T
    (stripParameter w.1, chordParameter w.2)) x
  simpa only [mixedStageCompatibleCoreSpatialFeatureMap, Function.comp_apply, ← hTube, S.compactTube_pullback] using h

include hTube in
/-- In ambient physical coordinates the true vertical derivative is the
inverse of the tube's literal frame. -/
theorem mixedStageCompatibleCoreSpatialVertical_eq_tube (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) (v : Fibre) :
    fiberDerivative F (χ w, x) v =
      dι (S.tube (w, x)) ((S.tube_frame w x hx).symm v) := by
  let q := (stripParameter w.1, chordParameter w.2)
  have hS : (fun a : Fibre ↦ S.tube (w, a)) =
      fun a ↦ mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, a) := by
    funext a
    rw [← S.compactTube_pullback, hTube]
  have hM : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ (fun a : Fibre ↦ S.tube (w, a)) x := by
    rw [hS]
    exact (contMDiff_mixedStageCompatibleCoreSpatialCompactTube_fiber G φ axes u T q).mdifferentiableAt (by simp)
  have he : (fun a : Fibre ↦ F (χ w, a)) =
      sphereProductInclusion D ∘ (fun a : Fibre ↦ S.tube (w, a)) :=
    funext (mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes u T S hTube w)
  have h := roundProduct_fiberDerivative_eq F (χ w) _ x
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).differentiable (by simp) _) hM he v
  rw [← S.tube_frame_symm w x hx v] at h
  exact h

include hTube in
/-- The Gram left inverse returns the exact actual frame on every
physical tangent vector at the displaced tube point. -/
theorem mixedStageCompatibleCoreSpatialRead_eq_tube (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius)
    (hq : (χ w, x) ∈ dom) (v : TangentSpace Iₛ (S.tube (w, x))) :
    mixedStageCompatibleCoreSpatialRead G φ axes u (χ w, x) (dι (S.tube (w, x)) v) = S.tube_frame w x hx v := by
  let e := S.tube_frame w x hx
  have h := mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes u T S hTube w x hx (e v)
  change _ = dι (S.tube (w, x)) (e.symm (e v)) at h
  rw [e.symm_apply_apply] at h
  rw [← h]
  exact mixedStageCompatibleCoreSpatialRead_apply G φ axes u _ hq _

include hTube in
/-- The horizontal ambient derivative along the actual strip agrees with
the native derivative holding the displacement fixed. -/
theorem mixedStageCompatibleCoreSpatialHorizontal_eq_tube (w : Point) (hw : w ∈ openStrip)
    (x : Fibre) (hx : x ∈ ball 0 S.radius) (a : Point) :
    mixedStageCompatibleCoreSpatialHorizontal G φ axes u (χ w, x) (fderivWithin ℝ χ closedStrip w a) =
      dι (S.tube (w, x)) (mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, x)) w a) := by
  have hClosed : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hN := stripClosed_mem_nhds hw
  have hχ₀ := (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes u T).differentiableOn (by simp) _ hClosed
  have hχ := hχ₀.differentiableAt hN
  have hF := (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).differentiable (by simp) (χ w, x)
  let f : Point → P := fun z ↦ S.tube (z, x)
  have hEq : F ∘ (fun z : Point ↦ (χ z, x)) = sphereProductInclusion D ∘ f :=
    funext fun z ↦ mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes u T S hTube z x
  have hι := (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp) (x := f w)
  rw [fderivWithin_of_mem_nhds hN]
  exact physical_horizontal_feature_derivative (I := Iₛ) (sphereProductInclusion D) f χ F w x hχ hF
    (spatialTube_heldFixed_mdifferentiableAt S w hw x hx) hι hEq a

include hTube in
private theorem mixedStageCompatibleCoreSpatialComplex_eq_tube (A : PairData (form := σ)) (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (v : TangentSpace Iₛ (S.tube (w, x))) :
    mixedStageCompatibleCoreSpatialComplex G φ axes u A.complexStructure (χ w, x) (dι (S.tube (w, x)) v) =
      dι (S.tube (w, x)) (A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) v) := by
  change roundSpatialAmbientStructure D A.complexStructure
    ((χ w).1, F (χ w, x)) (dι (S.tube (w, x)) v) = _
  rw [mixedStageCompatibleCoreSpatialFeatureMap_time G axes u T hw,
    mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes u T S hTube]
  exact roundSpatialAmbientStructure_apply_inclusion D A.complexStructure w.2 (S.tube (w, x)) v

include hTube in
/-- The finite principal coefficient is the literal conjugation of the
actual almost complex structure in the tube's own spatial frame. -/
theorem mixedStageCompatibleCoreSpatialPrincipal_eq_pair (A : PairData (form := σ)) (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (χ w, x) ∈ dom) :
    mixedStageCompatibleCoreSpatialPrincipal G φ axes u A.complexStructure (mixedStageCompatibleCoreSpatialJetAt G axes u T w, x) =
      S.pairPrincipalInFrame A w x := by
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  change mixedStageCompatibleCoreSpatialRead G φ axes u (χ w, x)
      (mixedStageCompatibleCoreSpatialComplex G φ axes u A.complexStructure (χ w, x) (fiberDerivative F (χ w, x) v)) =
    S.tube_frame w x hx
      (A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) ((S.tube_frame w x hx).symm v))
  rw [mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes u T S hTube w x hx,
    mixedStageCompatibleCoreSpatialComplex_eq_tube G φ axes u T S hTube A w hw,
    mixedStageCompatibleCoreSpatialRead_eq_tube G φ axes u T S hTube w x hx hq]

include hTube in
/-- The finite displacement residual is the exact native framed geometric
residual when the actual pair has the selected height vector field. -/
theorem mixedStageCompatibleCoreSpatialZerothResidual_eq_pair (A : PairData (form := σ))
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (axes)))
    (w : Point) (hw : w ∈ openStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (χ w, x) ∈ dom) :
    mixedStageCompatibleCoreSpatialZerothResidual G φ axes u A.complexStructure (mixedStageCompatibleCoreSpatialJetAt G axes u T w, x) =
      S.pairZerothResidualInFrame A w x := by
  simp only [SpatialStripTube.pairZerothResidualInFrame, dite_eq_left hx]
  let y := S.tube (w, x)
  let a : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, x)) w (1, 0)
  let b : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, x)) w (0, 1)
  let c : Fibre := chordVectorField A w.2 y
  let J : Fibre →L[ℝ] Fibre := A.complexStructure.tangentEndomorphism (w.2, y)
  let Lι : Fibre →L[ℝ] Ambient := dι y
  let L := mixedStageCompatibleCoreSpatialComplex G φ axes u A.complexStructure (χ w, x)
  change mixedStageCompatibleCoreSpatialRead G φ axes u (χ w, x)
    (mixedStageCompatibleCoreSpatialHorizontal G φ axes u (χ w, x) (fderivWithin ℝ χ closedStrip w (1, 0)) +
      L (mixedStageCompatibleCoreSpatialHorizontal G φ axes u (χ w, x) (fderivWithin ℝ χ closedStrip w (0, 1)) -
        spatialAmbientHeightField D (axes) (F (χ w, x)))) =
    S.tube_frame w x hx (a + J (b - c))
  have hC : spatialAmbientHeightField D (axes) (F (χ w, x)) = Lι c := by
    rw [mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes u T S hTube, spatialAmbientHeightField_eq]
    exact congrArg Lι ((congrFun (congrFun hHeight w.2) y).symm)
  have hₛ : mixedStageCompatibleCoreSpatialHorizontal G φ axes u (χ w, x) (fderivWithin ℝ χ closedStrip w (1, 0)) = Lι a :=
    mixedStageCompatibleCoreSpatialHorizontal_eq_tube G φ axes u T S hTube w hw x hx (1, 0)
  have hₜ : mixedStageCompatibleCoreSpatialHorizontal G φ axes u (χ w, x) (fderivWithin ℝ χ closedStrip w (0, 1)) = Lι b :=
    mixedStageCompatibleCoreSpatialHorizontal_eq_tube G φ axes u T S hTube w hw x hx (0, 1)
  rw [hₛ, hₜ, hC, ← map_sub]
  have hJ : L (Lι (b - c)) = Lι (J (b - c)) :=
    mixedStageCompatibleCoreSpatialComplex_eq_tube G φ axes u T S hTube A w (Ioo_subset_Icc_self hw) x (b - c)
  rw [hJ, ← map_add]
  exact mixedStageCompatibleCoreSpatialRead_eq_tube G φ axes u T S hTube w x hx hq _

end JainFirst.Pairwise
