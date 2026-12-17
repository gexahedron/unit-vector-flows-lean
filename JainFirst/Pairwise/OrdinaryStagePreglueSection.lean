module

public import JainFirst.Pairwise.OrdinaryStagePreglueFrame
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection
import all JainFirst.NativeInterface.V2.Strips

/-!
# The restored completed equation at an ordinary-stage geometric preglue

The centre is an arbitrary smooth map with the original two boundary
conditions. No Floer equation is imposed on that centre. The actual
finite geometric coefficients construct the full native completed
section. Restoring its measured centre residual gives the original
physical equation on its entire dense smooth core.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

section GeneralOffsetEquation

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E₀ Z H M₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [ProperSpace E₀]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
  [MetricSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
  {form : SmoothTwoForm I M₀} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E₀}
  (S : SpatialStripTube I (M := M₀) δ planes)
  (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (Gp : Z × E₀ → E₀ →L[ℝ] E₀) (Fp : Z × E₀ → E₀)
  (hG : ContDiffOn ℝ ∞ Gp (U ×ˢ ball 0 S.radius))
  (hF : ContDiffOn ℝ ∞ Fp (U ×ˢ ball 0 S.radius))
  (A : StripData form)

private theorem spatialOffset_ae_physical
    (hBackground : background ∈ boundedCompositionDomain U)
    (hPrincipal : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E₀) S.radius,
      Gp (background z, x) = S.pairPrincipalInFrame A z x)
    (hResidual : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : E₀) S.radius,
      Fp (background z, x) = S.pairZerothResidualInFrame A z x)
    (e : StripLp (E := E₀) 4)
    (he : (e : (ℝ × ℝ) → E₀) =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ Real.exp (δ * |z.1|) • Fp (background z, 0))
    {b : StripW1p δ planes 4} (hb : b ∈ S.core) :
    (S.spatialOffsetSection background U hU Gp Fp hG hF e b : (ℝ × ℝ) → E₀)
      =ᵐ[volume.restrict Floer.openStrip] fun z ↦
        Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z) := by
  obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
  have h := S.spatialOffsetSection_ae background U hU Gp Fp hG hF
    e he hBackground b (S.core_subset_region hb)
  filter_upwards [h, hjet,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hj hzOpen
  have hvalue := S.fullBoundedValue_smooth ξ b hξ hjet (Ioo_subset_Icc_self hzOpen)
  have hGeometry := S.frame_stripResidual_eq_featureCoefficients A background Gp Fp
    hPrincipal hResidual hb ξ hξ hjet hzOpen
  rw [hz, hvalue, hj, hGeometry]
  simp only [stripJet, Prod.smul_mk, map_smul, smul_add]

variable {L₀ L₁ : Set M₀} (input output : HamiltonianChord A L₀ L₁)

private def spatialOffsetChart (e : StripLp (E := E₀) 4) :
    StripSectionChart A input output 4 δ where
  planes := planes
  region := S.region
  core := S.core
  map := S.map
  frame := S.frame
  sectionMap := S.spatialOffsetSection background U hU Gp Fp hG hF e

private theorem spatialOffsetChart_realized
    (e : StripLp (E := E₀) 4) (lower upper : BraneData I M₀)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁) (hδ : 0 < δ)
    (hBackground : background ∈ boundedCompositionDomain U)
    (hResidual : ∀ b ∈ S.core,
      (S.spatialOffsetSection background U hU Gp Fp hG hF e b : (ℝ × ℝ) → E₀)
        =ᵐ[volume.restrict Floer.openStrip] fun z ↦
          Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z))
    (hLower : ∀ b ∈ S.core, ∀ x v,
      S.frame b (x, 0) v ∈ planes false x ↔ lower.TangentAt (stripMap (S.map b) (x, 0)) v)
    (hUpper : ∀ b ∈ S.core, ∀ x v,
      S.frame b (x, 1) v ∈ planes true x ↔ upper.TangentAt (stripMap (S.map b) (x, 1)) v)
    (hNorm : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ S.region, ∀ z ∈ Floer.closedStrip, ∀ v,
      ‖S.frame b z v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (S.map b) z) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (S.map b) z) v‖ ≤ C * ‖S.frame b z v‖) :
    (spatialOffsetChart S background U hU Gp Fp hG hF A input output e).SectionRealized
      A input output lower upper := by
  refine ⟨hL₀, hL₁, ?_, hδ, S.region_isOpen, S.core_subset_region,
    S.region_subset_closure_core, ?_,
    ⟨stripComplexJets, stripComplexJets_ae_eq, S.tubularChartRealization⟩,
    ?_, hLower, hUpper, strip_growing_trace_acceptance δ planes hδ.le, ?_, hNorm⟩
  · norm_num [NativeInterface.AdmissibleExponent]
  · exact contDiffOn_const.add (S.spatialSection_smooth background U hU Gp Fp hG hF hBackground)
  · intro b hb
    exact ⟨S.map_smooth_on_core hb, hResidual b hb⟩
  · intro b hb ξ v hξ hjet z hz
    exact S.hasMFDerivAt_map_variation (S.core_subset_region hb) ξ v hξ hjet z hz


end GeneralOffsetEquation

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem spatial_pairZerothResidual_zero_eq
    {E₀ H M₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
    [MetricSpace M₀] [ChartedSpace H M₀] [IsManifold I ∞ M₀]
    {form : SmoothTwoForm I M₀} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E₀}
    (S : SpatialStripTube I (M := M₀) δ planes) (A : StripData form)
    {z : ℝ × ℝ} (hz : z ∈ Floer.openStrip) :
    S.pairZerothResidualInFrame A z 0 = S.frame 0 z (stripResidual A (S.map 0) z) := by
  have hjet : ((0 : StripW1p δ planes 4).val : (ℝ × ℝ) → E₀ × E₀ × E₀) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ (fun _ : ℝ × ℝ ↦ (0 : E₀)) :=
    (Lp.coeFn_zero (E₀ × E₀ × E₀) 4 (volume.restrict Floer.openStrip)).trans
      (Eventually.of_forall fun z ↦ by simp [stripJet]; rfl)
  have h := S.frame_stripResidual_eq_pairCoefficients A S.zero_mem_core
    (fun _ ↦ 0) contDiffOn_const hjet hz
  simpa only [fderivWithin_const_apply, zero_apply, map_zero, zero_add] using h.symm

variable (axes : Dart E → Vec3) {s : Finset E}
  (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes))
  (A : StripData (sphereProductForm (Dart E))) (δ : ℝ)

/-- The actual tube and finite coefficients on the original moving-plane
completion. All geometric identities are proved by the constructor below. -/
structure CoefficientSection where
  tube : SpatialStripTube Iₛ (M := Pt) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m T)
  background : Point →ᵇ Jets
  domain : Set Jets
  domain_open : IsOpen domain
  principal_smooth : ContDiffOn ℝ ∞
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure)
    (domain ×ˢ ball (0 : Fibre) tube.radius)
  residual_smooth : ContDiffOn ℝ ∞
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure)
    (domain ×ˢ ball (0 : Fibre) tube.radius)
  background_mem : background ∈ boundedCompositionDomain domain
  background_eq : ∀ z ∈ Floer.closedStrip,
    background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z
  compactTube_eq : tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m T
  map_zero : tube.map 0 = m.map
  ends_fixed : ∀ b t,
    tube.map b (chordStart, t) = m.map (chordStart, t) ∧
      tube.map b (chordFinish, t) = m.map (chordFinish, t)
  coefficients : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
    mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure (background z, x) =
      tube.pairPrincipalInFrame A z x ∧
    mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure (background z, x) =
      tube.pairZerothResidualInFrame A z x
  boundary_tangent : ∀ b ∈ tube.region, ∀ (side : Bool) (x : ℝ)
      (v : TangentSpace Iₛ (stripMap (tube.map b) (x, if side then 1 else 0))),
    tube.frame b (x, if side then 1 else 0) v ∈
        mixedStageCompatibleCoreSpatialPlanes G φ axes m T side x ↔
      (mixedStageBoundaryBrane G φ s side).TangentAt
        (stripMap (tube.map b) (x, if side then 1 else 0)) v
  frame_bound : ∃ C > (0 : ℝ), ∀ b ∈ tube.region, ∀ z ∈ Floer.closedStrip,
      ∀ v : TangentSpace Iₛ (stripMap (tube.map b) z),
    ‖tube.frame b z v‖ ≤ C * ‖tangentSpaceCastModel Iₛ (stripMap (tube.map b) z) v‖ ∧
      ‖tangentSpaceCastModel Iₛ (stripMap (tube.map b) z) v‖ ≤ C * ‖tube.frame b z v‖

/-- Construct the true finite coefficients for an arbitrary geometric core,
using only its bounded first-jet background and its original Hamiltonian. -/
theorem exists_coefficientSection_of_jetBackground
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hδ : 0 ≤ δ) (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z)
    (hCompact : closure (range background) ⊆
      Prod.fst ⁻¹' range (mixedStageCompatibleCoreSpatialFeatures G axes m T)) :
    Nonempty (CoefficientSection G φ axes m T A δ) := by
  have hHeight := mixedStageCompatibleCore_chordVectorField axes hH
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m T
  obtain ⟨S, hRad, hTube, hMap, hEnd, hPlanes, hNorm⟩ :=
    exists_mixedStageCompatibleCore_spatialStripTube G φ axes m T δ hδ r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ b ↦ hRange (hCompact b)
  have hDomain : U ×ˢ ball (0 : Fibre) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hG := (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure).mono hDomain
  have hF := (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure).mono hDomain
  have hC (z : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      (mixedStageCompatibleCoreSpatialFeatureMap G axes m T z, x) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  refine ⟨⟨S, background, U, hU, hG, hF, hB, hJet, hTube, hMap, hEnd, ?_, hPlanes, hNorm⟩⟩
  intro z hz x hx
  rw [hJet z (Ioo_subset_Icc_self hz)]
  exact ⟨mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes m T S hTube A
      z (Ioo_subset_Icc_self hz) x hx (hC z x hx),
    mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes m T S hTube A hHeight
      z hz x hx (hC z x hx)⟩

namespace CoefficientSection

variable {G φ axes m T A δ}
  (C : CoefficientSection G φ axes m T A δ)

local notation "Planes" => mixedStageCompatibleCoreSpatialPlanes G φ axes m T
local notation "Gp" => mixedStageCompatibleCoreSpatialPrincipal G φ axes m A.complexStructure
local notation "Fp" => mixedStageCompatibleCoreSpatialZerothResidual G φ axes m A.complexStructure
local notation "W" => StripW1p δ Planes 4
local notation "Y" => StripLp (E := Fibre) 4

/-- The literal native full-state equation, with its actual centre term. -/
def equation (e : Y) : W → Y :=
  C.tube.spatialOffsetSection C.background C.domain C.domain_open Gp Fp
    C.principal_smooth C.residual_smooth e

@[simp] theorem equation_zero (e : Y) : C.equation e 0 = e :=
  C.tube.spatialOffsetSection_zero C.background C.domain C.domain_open Gp Fp
    C.principal_smooth C.residual_smooth e

/-- Its derivative is computed from the same nonlinear coefficient maps. -/
theorem equation_hasFDerivAt_zero (e : Y) :
    HasFDerivAt (C.equation e)
      (C.tube.spatialLinearization C.background C.domain C.domain_open Gp Fp
        C.principal_smooth C.residual_smooth) 0 :=
  C.tube.spatialOffsetSection_hasFDerivAt_zero C.background C.domain C.domain_open Gp Fp
    C.principal_smooth C.residual_smooth e C.background_mem

/-- The zeroth coefficient is the actual Floer residual of the preglue,
in the same centre frame that is used for every displaced state. -/
theorem centreResidual_eq {z : Point} (hz : z ∈ Floer.openStrip) :
    Fp (C.background z, 0) = C.tube.frame 0 z (stripResidual A (C.tube.map 0) z) := by
  exact (C.coefficients z hz 0 (mem_ball_self C.tube.radius_pos)).2.trans
    (spatial_pairZerothResidual_zero_eq C.tube A hz)

/-- Exact norm readout at the original preglue; the constant is one. -/
theorem centreResidual_norm {z : Point} (hz : z ∈ Floer.openStrip) :
    ‖Fp (C.background z, 0)‖ = ‖(show Fibre from stripResidual A m.map z)‖ := by
  exact (congrArg (fun x : Fibre ↦ ‖x‖) (C.centreResidual_eq hz)).trans
    ((frame_zero_norm G φ axes m T C.tube C.compactTube_eq (Ioo_subset_Icc_self hz)
      (show Fibre from stripResidual A (C.tube.map 0) z)).trans
      (congrArg (fun f : C(ChordInterval × ChordInterval, Pt) ↦
        ‖(show Fibre from stripResidual A f z)‖) C.map_zero))

/-- The original compactified maps and genuine moving-boundary completion. -/
def chart (input output : mixedStageChord G A s) (e : Y) :
    StripSectionChart (I := Iₛ) (M := Pt) A input output 4 δ where
  planes := Planes
  region := C.tube.region
  core := C.tube.core
  map := C.tube.map
  frame := C.tube.frame
  sectionMap := C.equation e

/-- On every smooth core state, restoring the centre term recovers the
original physical equation, rather than a section with its value subtracted. -/
theorem equation_ae_residual (e : Y)
    (he : (e : Point → Fibre) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • Fp (C.background z, 0))
    {b : W} (hb : b ∈ C.tube.core) :
    (C.equation e b : Point → Fibre) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • C.tube.frame b z (stripResidual A (C.tube.map b) z) := by
  exact spatialOffset_ae_physical C.tube C.background C.domain C.domain_open Gp Fp
    C.principal_smooth C.residual_smooth A C.background_mem
    (fun z hz x hx ↦ (C.coefficients z hz x hx).1)
    (fun z hz x hx ↦ (C.coefficients z hz x hx).2) e he hb

/-- Full native section realization at a nonzero-residual geometric centre.
Only membership of the constructed offset in the original L4 target is
needed; the physical identity on the complete core is proved above. -/
theorem chart_realized (input output : mixedStageChord G A s) (hδ : 0 < δ) (e : Y)
    (he : (e : Point → Fibre) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • Fp (C.background z, 0)) :
    (C.chart input output e).SectionRealized A input output B₀ (nativeStageBrane s) := by
  refine spatialOffsetChart_realized C.tube C.background C.domain C.domain_open Gp Fp
    C.principal_smooth C.residual_smooth A input output e B₀ (nativeStageBrane s)
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s) hδ
    C.background_mem (fun b hb ↦ C.equation_ae_residual e he hb) ?_ ?_ C.frame_bound
  · intro b hb x v
    exact C.boundary_tangent b (C.tube.core_subset_region hb) false x v
  · intro b hb x v
    exact C.boundary_tangent b (C.tube.core_subset_region hb) true x v

end CoefficientSection

end JainFirst.Pairwise.OrdinaryStagePreglue
