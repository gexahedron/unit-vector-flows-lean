module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeHilbertPair
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
public import JainFirst.Floer.V4.PairExistence.SpatialRelativeCurrentDerivative
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.Floer.Strip

/-! One actual Fredholm universal chart with all original spatial data retained. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 13500000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {Collar : Set (Dart E → UnitSphere)}
  (A : RoundGraphRelativeHilbertPair G φ X Y Collar) (a₀ : HilbertParameters)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Ref" => roundGraphHeightPairData G φ X Y
local notation "L" Z => V2.decoratedLabels G Z
local notation "B" Z => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Λ" => HilbertParameters
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {input output : HamiltonianChord (A.data a₀) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (v : Strip (A.data a₀) input output) (δ : ℝ)

local notation "u" => HeightGraphStripMap.ofStrip G X Y v
local notation "Z" => StripLp (E := Fibre) 4
local notation "g" a => roundGraphSpatialPrincipal G φ u (StripData.complexStructure (A.data a))
local notation "f" a => roundGraphSpatialZerothResidual G φ u (StripData.complexStructure (A.data a))

/-- Actual full-state tube, geometric coefficient domain, and relative
joint section at one nonstationary strip. -/
structure RoundGraphRelativeJointCenter where
  transport : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)
  certified : ∀ d, SphereStripCertifiedTails
    (stripSphereCoordinate (heightGraphStripStraightenedMap G X Y φ u) d)
    (transport.coords d).matrix
  background : Point →ᵇ Jets
  background_jet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u transport w
  tube : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ u transport)
  tube_literal : tube.compactTube = roundGraphSpatialCompactTube G φ u transport
  tube_center : tube.map 0 = v.map
  features : Set Jets
  features_open : IsOpen features
  background_mem : background ∈ boundedCompositionDomain features
  domain : features ×ˢ ball (0 : Fibre) tube.radius ⊆
    roundGraphSpatialPrimary ⁻¹' roundGraphSpatialCoefficientDomain G φ u
  gSmooth : ∀ a : Λ, ContDiffOn ℝ ∞ (g a) (features ×ˢ ball (0 : Fibre) tube.radius)
  fSmooth : ∀ a : Λ, ContDiffOn ℝ ∞ (f a) (features ×ˢ ball (0 : Fibre) tube.radius)
  section_realized :
    (tube.spatialSectionChart background features features_open (g a₀) (f a₀)
      (gSmooth a₀) (fSmooth a₀) (A.data a₀) input output).SectionRealized
      (A.data a₀) input output (B X) (B Y)
  region : Set (StripW1p δ (roundGraphSpatialPlanes G φ u transport) 4)
  region_open : IsOpen region
  zero_mem : 0 ∈ region
  region_subset : region ⊆ tube.region
  equation : StripW1p δ (roundGraphSpatialPlanes G φ u transport) 4 × Λ → Z
  equation_smooth : ContDiffOn ℝ ∞ equation (region ×ˢ univ)
  equation_literal : ∀ b ∈ region ∩ tube.core, ∀ a : Λ, equation (b, a) =ᵐ[μ] fun w ↦
    Real.exp (δ * |w.1|) • tube.frame b w (stripResidual (A.data a) (tube.map b) w)
  equation_zero : equation (0, a₀) = 0
  left_fredholm : ((fderiv ℝ equation (0, a₀)).comp (ContinuousLinearMap.inl ℝ _ Λ)).IsFredholm
  derivative_onto : Surjective (fderiv ℝ equation (0, a₀))

theorem roundGraphRelativeHilbertPair_vectorField (a : Λ) :
    chordVectorField (A.data a) =
      fun _ ↦ (F).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
  calc
    chordVectorField (A.data a) = chordVectorField Ref := by
      unfold chordVectorField
      rw [A.sameHamiltonian a]
    _ = _ := roundGraphHeightPairData_vectorField G φ X Y

variable {v δ}

/-- The retained actual spatial derivative at any represented state has
the same derivative as the corresponding fixed slice of the joint section. -/
theorem RoundGraphRelativeJointCenter.fderiv_fixedSpatial
    (C : RoundGraphRelativeJointCenter G φ A a₀ v δ) (a : Λ) {b}
    (hb : b ∈ C.region) :
    fderiv ℝ (fun x ↦ C.equation (x, a)) b =
      fderiv ℝ (C.tube.spatialSection C.background C.features C.features_open
        (g a) (f a) (C.gSmooth a) (C.fSmooth a)) b := by
  have hDom (w : Point) (hw : w ∈ openStrip) (x : Fibre) (hx : x ∈ ball 0 C.tube.radius) :
      (roundGraphSpatialFeatureMap G φ u C.transport w, x) ∈ roundGraphSpatialCoefficientDomain G φ u := by
    have hc := Ioo_subset_Icc_self hw
    have hB := C.background_mem (subset_closure (mem_range_self w))
    rw [C.background_jet w hc] at hB
    exact C.domain (show (roundGraphSpatialJetAt G φ u C.transport w, x) ∈
      C.features ×ˢ ball 0 C.tube.radius from ⟨hB, hx⟩)
  refine C.tube.fderiv_eq_currentSpatialSection C.background C.features C.features_open
    (A.data a) (g a) (f a) (C.gSmooth a) (C.fSmooth a) C.background_mem
    ?_ ?_ C.region C.region_open C.zero_mem C.region_subset (fun x ↦ C.equation (x, a))
    (C.equation_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hb ↦ ⟨hb, mem_univ _⟩)) (fun x hx ↦ C.equation_literal x hx a) b hb
  · intro w hw x hx
    rw [C.background_jet w (Ioo_subset_Icc_self hw)]
    exact roundGraphSpatialPrincipal_eq_pair G φ u C.transport C.tube C.tube_literal (A.data a)
      w (Ioo_subset_Icc_self hw) x hx (hDom w hw x hx)
  · intro w hw x hx
    rw [C.background_jet w (Ioo_subset_Icc_self hw)]
    exact roundGraphSpatialZerothResidual_eq_pair G φ u C.transport C.tube C.tube_literal (A.data a)
      (roundGraphRelativeHilbertPair_vectorField G φ A a) w hw x hx (hDom w hw x hx)

end JainFirst.Floer.V4
