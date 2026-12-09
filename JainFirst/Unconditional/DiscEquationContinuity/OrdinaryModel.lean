module

public import JainFirst.Unconditional.DiscEquationContinuity.OrdinaryBackground
public import JainFirst.Unconditional.DiscEquationContinuity.Readers
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPositiveScaleEquationReadback

/-!
# Exact ordinary residual in the fixed Banach parameter model

The source is the measured completion at the original reference scale.
Each reader is the actual retained scale identification. The zeroth
coefficient is factored only after retaining the original nonzero centre.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscEquationContinuity

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear DiscScaleFrames
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pos" => Ioi (0 : ℝ)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
  (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Bkg" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "tag" => (⟨stage,c⟩ : RetainedOrdinaryDiscTag P)
local notation "D" => (ordinaryFrames W hw stage c node a₀)
local notation "A" => (D).gauge.neighborhood
local notation "SectionAt" a:max => W.ordinaryMeasured stage c node (a : Pos).val (a : Pos).property
local notation "X₀" => FaceConformalW1p c.2.1 node a₀.val δ (SectionAt a₀).native.chart.planes
local notation "Params" => RestoredBanachParameter X₀ Bkg Fibre

local instance : ProperSpace Bkg := by
  let : FiniteDimensional ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.finiteDimensional
  let : FiniteDimensional ℝ (Dart E → Matrix (Fin 3) (Fin 3) ℝ) := inferInstance
  let : FiniteDimensional ℝ (Dart E → Fin 3 → ℝ) := inferInstance
  let : FiniteDimensional ℝ (RoundGraphSpatialFeature E) := by
    change FiniteDimensional ℝ
      (ℝ × ((Dart E → Fin 3 → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ)))
    infer_instance
  let : FiniteDimensional ℝ (RoundGraphSpatialJetFeatures E) := by
    change FiniteDimensional ℝ (RoundGraphSpatialFeature E ×
      (RoundGraphSpatialFeature E × RoundGraphSpatialFeature E))
    infer_instance
  let : FiniteDimensional ℝ Bkg := inferInstance
  exact FiniteDimensional.proper ℝ Bkg

/-- Actual original source readers with a supplied continuous extension
of the same background and same nonzero offset. -/
def ordinaryParameter (β : A → Point →ᵇ Bkg) (offset : A → StripLp (E := Fibre) 4)
    (a : A) : Params :=
  let value : X₀ →L[ℝ] (Point →ᵇ Fibre) :=
    valueReader (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a
  let ds : X₀ →L[ℝ] StripLp (E := Fibre) 4 :=
    dsReader (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a
  let dt : X₀ →L[ℝ] StripLp (E := Fibre) 4 :=
    dtReader (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a
  let d0 : X₀ →L[ℝ] StripLp (E := Fibre) 4 :=
    d0Reader (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a
  ⟨β a, ⟨value, ⟨⟨ds, ⟨dt, d0⟩⟩, offset a⟩⟩⟩

theorem continuous_ordinaryParameter
    (β : A → Point →ᵇ Bkg) (offset : A → StripLp (E := Fibre) 4)
    (hβ : Continuous β) (hOffset : Continuous offset) :
    Continuous (ordinaryParameter W hw stage c node a₀ β offset) := by
  have hr := continuous_readers (E := Fibre) (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D
  exact hβ.prodMk (hr.2.2.2.prodMk ((hr.1.prodMk (hr.2.1.prodMk hr.2.2.1)).prodMk hOffset))

/-- Compact containment of the original background supplies the model
domain at zero. No small Sobolev norm is assumed for an existing strip. -/
theorem ordinaryParameter_zero_mem
    {U K : Set Bkg} (hK : IsCompact K) (hKU : K ⊆ U)
    (β : A → Point →ᵇ Bkg) (offset : A → StripLp (E := Fibre) 4)
    (hRange : ∀ a z, β a z ∈ K) (a : A) :
    (ordinaryParameter W hw stage c node a₀ β offset a,0) ∈
      restoredParameterDomain (X := X₀) (Z := Bkg) (V := Fibre) U W.radius := by
  have hBg : β a ∈ boundedCompositionDomain U :=
    (closure_minimal (range_subset_iff.mpr (hRange a)) hK.isClosed).trans hKU
  change spatialGluingParameterPair (β a) (valueReader D a 0) ∈
    boundedCompositionDomain (U ×ˢ ball (0:Fibre) W.radius)
  rw [map_zero]
  exact spatialGluingParameterPair_mem_domain hBg (mem_ball_self W.radius_pos)

/-- The literal original flattened equation, retaining its centre
residual and using precisely the encoded measured jet slots. -/
theorem ordinaryFlatEquation_ae (hW : W.PhysicalDomains)
    (a : A) (v : X₀) (hv : (D).source a v ∈ (SectionAt a.val).region) :
    flatEquation D a v =ᵐ[ν] fun z ↦
      ordinaryFlatCentre W stage c node a.val z + (((D).source a v).val z).2.1 +
      ordinaryFixedPhysicalPrincipal tag
        (ordinaryActualScaledBackground W tag node a.val.val a.val.property z,
          (SectionAt a.val).readValue ((D).source a v) z) (((D).source a v).val z).2.2 +
      fiberHadamardFactor (ordinaryFixedPhysicalZeroth tag)
        (ordinaryActualScaledBackground W tag node a.val.val a.val.property z,
          (SectionAt a.val).readValue ((D).source a v) z) (((D).source a v).val z).1 := by
  have he := ordinaryMeasured_equation_flatten_ae_fixed_factored
    W tag node hw hW a.val.property ((D).source a) v hv
  have h0 := ordinaryMeasured_centre_flatten_ae_fixed_scaledZ
    W tag node hw hW a.val.property
  filter_upwards [he,h0] with z hz h0z
  change ordinaryFlatCentre W stage c node a.val z = _ at h0z
  change flatEquation D a v z = _ at hz
  rw [hz,h0z]

/-- Equality to the Banach-smooth model is an equality of the actual
L4 elements, on the true original chart region. -/
theorem ordinaryFlatEquation_eq_model (hW : W.PhysicalDomains)
    {U : Set Bkg} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalPrincipal tag)
      (U ×ˢ ball (0:Fibre) W.radius))
    (hZ : ContDiffOn ℝ ∞ (ordinaryFixedPhysicalZeroth tag)
      (U ×ˢ ball (0:Fibre) W.radius))
    (β : A → Point →ᵇ Bkg) (offset : A → StripLp (E := Fibre) 4)
    (a : A)
    (hβ : ∀ z ∈ Floer.closedStrip, β a z =
      ordinaryActualScaledBackground W tag node a.val.val a.val.property z)
    (hOffset : offset a = ordinaryFlatCentre W stage c node a.val)
    (v : X₀) (hv : (D).source a v ∈ (SectionAt a.val).region)
    (hDomain : (ordinaryParameter W hw stage c node a₀ β offset a,v) ∈
      restoredParameterDomain (X := X₀) (Z := Bkg) (V := Fibre) U W.radius) :
    let hHad := contDiffOn_fiberHadamardFactor hU isOpen_ball
      (convex_ball (0:Fibre) W.radius) (mem_ball_self W.radius_pos) hZ
    flatEquation D a v = restoredBanachEquation (X := X₀) (Z := Bkg) (V := Fibre)
      (ordinaryFixedPhysicalPrincipal tag)
      (fiberHadamardFactor (ordinaryFixedPhysicalZeroth tag)) U W.radius
      hG.continuousOn hHad.continuousOn
      (ordinaryParameter W hw stage c node a₀ β offset a,v) := by
  dsimp only
  let p := ordinaryParameter W hw stage c node a₀ β offset a
  let hHad := contDiffOn_fiberHadamardFactor hU isOpen_ball
    (convex_ball (0:Fibre) W.radius) (mem_ball_self W.radius_pos) hZ
  have hModel := NativeTrineRestoredEquation.equation_ae
    (fun p : Params ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ p.2.2.1.1) (fun p ↦ p.2.2.1.2.1) (fun p ↦ p.2.2.1.2.2)
    (fun p ↦ p.2.2.2) (ordinaryFixedPhysicalPrincipal tag)
    (fiberHadamardFactor (ordinaryFixedPhysicalZeroth tag)) U W.radius
    hG.continuousOn hHad.continuousOn p v hDomain
  change restoredBanachEquation (X := X₀) (Z := Bkg) (V := Fibre)
    (ordinaryFixedPhysicalPrincipal tag)
    (fiberHadamardFactor (ordinaryFixedPhysicalZeroth tag)) U W.radius
    hG.continuousOn hHad.continuousOn (p,v) =ᵐ[ν] fun z ↦
      offset a z + dsReader D a v z +
      ordinaryFixedPhysicalPrincipal tag (β a z,valueReader D a v z) (dtReader D a v z) +
      fiberHadamardFactor (ordinaryFixedPhysicalZeroth tag)
        (β a z,valueReader D a v z) (d0Reader D a v z) at hModel
  apply Lp.ext
  filter_upwards [ordinaryFlatEquation_ae W hw stage c node a₀ hW a v hv,
    hModel,readers_ae D a v,Floer.openStrip_ae] with z hActual hModelz hReaders hz
  rw [hActual,hModelz,hOffset,hβ z (Ioo_subset_Icc_self hz),
    valueReader_eq D a v (Ioo_subset_Icc_self hz),hReaders.1,hReaders.2.1,hReaders.2.2]

end JainFirst.Unconditional.DiscEquationContinuity
