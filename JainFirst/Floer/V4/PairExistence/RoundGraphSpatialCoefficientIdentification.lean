module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.Data
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Identify finite features with the exact native moving-frame residual

The ambient derivative chain is evaluated along the actual strip in its
native tube. The Gram inverse cancels this tube's own vertical derivative,
so both coefficients agree with the native first-chain-rule coefficients.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section HorizontalChain

variable {E H M Z B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

local notation "Point" => (ℝ × ℝ)

private theorem spatialTube_heldFixed_mdifferentiableAt
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (w : Point) (hw : w ∈ openStrip)
    (x : E) (hx : x ∈ ball 0 T.radius) :
    MDifferentiableAt 𝓘(ℝ, Point) I (fun z ↦ T.tube (z, x)) w := by
  have hT : MDifferentiableAt 𝓘(ℝ, Point × E) I T.tube (w, x) :=
    (T.tube_smooth.mdifferentiableOn (by simp) _ ⟨Ioo_subset_Icc_self hw, hx⟩).mdifferentiableAt
      (prod_mem_nhds (stripClosed_mem_nhds hw) (isOpen_ball.mem_nhds hx))
  have hWx : HasFDerivAt (fun z : Point ↦ (z, x)) (ContinuousLinearMap.inl ℝ Point E) w :=
    (hasFDerivAt_id w).prodMk (hasFDerivAt_const x w)
  exact hT.comp w hWx.differentiableAt.mdifferentiableAt

private theorem physical_horizontal_feature_derivative
    (i : M → B) (f : Point → M) (χ : Point → Z) (F : Z × E → B) (w : Point) (x : E)
    (hχ : DifferentiableAt ℝ χ w) (hF : DifferentiableAt ℝ F (χ w, x))
    (hf : MDifferentiableAt 𝓘(ℝ, Point) I f w) (hi : MDifferentiableAt I 𝓘(ℝ, B) i (f w))
    (he : F ∘ (fun z : Point ↦ (χ z, x)) = i ∘ f) (a : Point) :
    fderiv ℝ F (χ w, x) (fderiv ℝ χ w a, 0) =
      mfderiv I 𝓘(ℝ, B) i (f w) (mfderiv 𝓘(ℝ, Point) I f w a) := by
  have hχx := hχ.hasFDerivAt.prodMk (hasFDerivAt_const x w)
  have hcomp := hF.hasFDerivAt.comp w hχx
  have hman := (hi.hasMFDerivAt.comp w hf.hasMFDerivAt).hasFDerivAt
  rw [he] at hcomp
  exact DFunLike.congr_fun (hcomp.unique hman) a

end HorizontalChain

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Plans" => roundGraphSpatialPlanes G φ u T
local notation "σ" => sphereProductForm D
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "F" => roundGraphSpatialAmbient G φ u
local notation "dom" => roundGraphSpatialCoefficientDomain G φ u
local notation "dι" => (mfderiv Iₛ Iₐ (sphereProductInclusion D))

variable {δ : ℝ}
variable (S : JainFirst.NativeInterface.V2.SpatialStripTube (sphereProductModel (Dart E))
  (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
variable (hTube : SpatialStripTube.compactTube S = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- The finite ambient formula is the inclusion of the actual tube. -/
theorem roundGraphSpatialAmbient_eq_tube (w : Point) (x : Fibre) :
    F (χ w, x) = sphereProductInclusion D (S.tube (w, x)) := by
  have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T
    (stripParameter w.1, chordParameter w.2)) x
  simpa only [roundGraphSpatialFeatureMap, Function.comp_apply, ← hTube, S.compactTube_pullback] using h

include hTube in
/-- In ambient physical coordinates the true vertical derivative is the
inverse of the tube's literal frame. -/
theorem roundGraphSpatialVertical_eq_tube (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) (v : Fibre) :
    fiberDerivative F (χ w, x) v =
      dι (S.tube (w, x)) ((S.tube_frame w x hx).symm v) := by
  let q := (stripParameter w.1, chordParameter w.2)
  have hS : (fun a : Fibre ↦ S.tube (w, a)) =
      fun a ↦ roundGraphSpatialCompactTube G φ u T (q, a) := by
    funext a
    rw [← S.compactTube_pullback, hTube]
  have hM : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ (fun a : Fibre ↦ S.tube (w, a)) x := by
    rw [hS]
    exact (contMDiff_roundGraphSpatialCompactTube_fiber G φ u T q).mdifferentiableAt (by simp)
  have he : (fun a : Fibre ↦ F (χ w, a)) =
      sphereProductInclusion D ∘ (fun a : Fibre ↦ S.tube (w, a)) :=
    funext (roundGraphSpatialAmbient_eq_tube G φ u T S hTube w)
  have h := roundProduct_fiberDerivative_eq F (χ w) _ x
    ((contDiff_roundGraphSpatialAmbient G φ u).differentiable (by simp) _) hM he v
  rw [← S.tube_frame_symm w x hx v] at h
  exact h

include hTube in
/-- The Gram left inverse returns the exact actual frame on every
physical tangent vector at the displaced tube point. -/
theorem roundGraphSpatialRead_eq_tube (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius)
    (hq : (χ w, x) ∈ dom) (v : TangentSpace Iₛ (S.tube (w, x))) :
    roundGraphSpatialRead G φ u (χ w, x) (dι (S.tube (w, x)) v) = S.tube_frame w x hx v := by
  let e := S.tube_frame w x hx
  have h := roundGraphSpatialVertical_eq_tube G φ u T S hTube w x hx (e v)
  change _ = dι (S.tube (w, x)) (e.symm (e v)) at h
  rw [e.symm_apply_apply] at h
  rw [← h]
  exact roundGraphSpatialRead_apply G φ u _ hq _

include hTube in
/-- The horizontal ambient derivative along the actual strip agrees with
the native derivative holding the displacement fixed. -/
theorem roundGraphSpatialHorizontal_eq_tube (w : Point) (hw : w ∈ openStrip)
    (x : Fibre) (hx : x ∈ ball 0 S.radius) (a : Point) :
    roundGraphSpatialHorizontal G φ u (χ w, x) (fderivWithin ℝ χ closedStrip w a) =
      dι (S.tube (w, x)) (mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, x)) w a) := by
  have hClosed : w ∈ closedStrip := Ioo_subset_Icc_self hw
  have hN := stripClosed_mem_nhds hw
  have hχ₀ := (contDiffOn_roundGraphSpatialFeatureMap G φ u T).differentiableOn (by simp) _ hClosed
  have hχ := hχ₀.differentiableAt hN
  have hF := (contDiff_roundGraphSpatialAmbient G φ u).differentiable (by simp) (χ w, x)
  let f : Point → P := fun z ↦ S.tube (z, x)
  have hEq : F ∘ (fun z : Point ↦ (χ z, x)) = sphereProductInclusion D ∘ f :=
    funext fun z ↦ roundGraphSpatialAmbient_eq_tube G φ u T S hTube z x
  have hι := (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp) (x := f w)
  rw [fderivWithin_of_mem_nhds hN]
  exact physical_horizontal_feature_derivative (I := Iₛ) (sphereProductInclusion D) f χ F w x hχ hF
    (spatialTube_heldFixed_mdifferentiableAt S w hw x hx) hι hEq a

include hTube in
private theorem roundGraphSpatialComplex_eq_tube (A : PairData (form := σ)) (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (v : TangentSpace Iₛ (S.tube (w, x))) :
    roundGraphSpatialComplex G φ u A.complexStructure (χ w, x) (dι (S.tube (w, x)) v) =
      dι (S.tube (w, x)) (A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) v) := by
  change roundSpatialAmbientStructure D A.complexStructure
    ((χ w).1, F (χ w, x)) (dι (S.tube (w, x)) v) = _
  rw [roundGraphSpatialFeatureMap_time G φ u T hw,
    roundGraphSpatialAmbient_eq_tube G φ u T S hTube]
  exact roundSpatialAmbientStructure_apply_inclusion D A.complexStructure w.2 (S.tube (w, x)) v

include hTube in
/-- The finite principal coefficient is the literal conjugation of the
actual almost complex structure in the tube's own spatial frame. -/
theorem roundGraphSpatialPrincipal_eq_pair (A : PairData (form := σ)) (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (χ w, x) ∈ dom) :
    roundGraphSpatialPrincipal G φ u A.complexStructure (roundGraphSpatialJetAt G φ u T w, x) =
      S.pairPrincipalInFrame A w x := by
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  change roundGraphSpatialRead G φ u (χ w, x)
      (roundGraphSpatialComplex G φ u A.complexStructure (χ w, x) (fiberDerivative F (χ w, x) v)) =
    S.tube_frame w x hx
      (A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) ((S.tube_frame w x hx).symm v))
  rw [roundGraphSpatialVertical_eq_tube G φ u T S hTube w x hx,
    roundGraphSpatialComplex_eq_tube G φ u T S hTube A w hw,
    roundGraphSpatialRead_eq_tube G φ u T S hTube w x hx hq]

include hTube in
/-- The finite displacement residual is the exact native framed geometric
residual when the actual pair has the selected height vector field. -/
theorem roundGraphSpatialZerothResidual_eq_pair (A : PairData (form := σ))
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (w : Point) (hw : w ∈ openStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (χ w, x) ∈ dom) :
    roundGraphSpatialZerothResidual G φ u A.complexStructure (roundGraphSpatialJetAt G φ u T w, x) =
      S.pairZerothResidualInFrame A w x := by
  simp only [SpatialStripTube.pairZerothResidualInFrame, dite_eq_left hx]
  let y := S.tube (w, x)
  let a : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, x)) w (1, 0)
  let b : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun z ↦ S.tube (z, x)) w (0, 1)
  let c : Fibre := chordVectorField A w.2 y
  let J : Fibre →L[ℝ] Fibre := A.complexStructure.tangentEndomorphism (w.2, y)
  let Lι : Fibre →L[ℝ] Ambient := dι y
  let L := roundGraphSpatialComplex G φ u A.complexStructure (χ w, x)
  change roundGraphSpatialRead G φ u (χ w, x)
    (roundGraphSpatialHorizontal G φ u (χ w, x) (fderivWithin ℝ χ closedStrip w (1, 0)) +
      L (roundGraphSpatialHorizontal G φ u (χ w, x) (fderivWithin ℝ χ closedStrip w (0, 1)) -
        spatialAmbientHeightField D (roundGraphHeightAxes G φ X Y) (F (χ w, x)))) =
    S.tube_frame w x hx (a + J (b - c))
  have hC : spatialAmbientHeightField D (roundGraphHeightAxes G φ X Y) (F (χ w, x)) = Lι c := by
    rw [roundGraphSpatialAmbient_eq_tube G φ u T S hTube, spatialAmbientHeightField_eq]
    exact congrArg Lι ((congrFun (congrFun hHeight w.2) y).symm)
  have hₛ : roundGraphSpatialHorizontal G φ u (χ w, x) (fderivWithin ℝ χ closedStrip w (1, 0)) = Lι a :=
    roundGraphSpatialHorizontal_eq_tube G φ u T S hTube w hw x hx (1, 0)
  have hₜ : roundGraphSpatialHorizontal G φ u (χ w, x) (fderivWithin ℝ χ closedStrip w (0, 1)) = Lι b :=
    roundGraphSpatialHorizontal_eq_tube G φ u T S hTube w hw x hx (0, 1)
  rw [hₛ, hₜ, hC, ← map_sub]
  have hJ : L (Lι (b - c)) = Lι (J (b - c)) :=
    roundGraphSpatialComplex_eq_tube G φ u T S hTube A w (Ioo_subset_Icc_self hw) x (b - c)
  rw [hJ, ← map_add]
  exact roundGraphSpatialRead_eq_tube G φ u T S hTube w x hx hq _

end JainFirst.Floer.V4
