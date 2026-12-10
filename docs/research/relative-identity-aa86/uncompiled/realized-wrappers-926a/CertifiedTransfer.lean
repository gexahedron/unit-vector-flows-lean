module

public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedStateReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
public import JainFirst.Unconditional.CrossBlock.Interface
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.NativeInterface.V2.StripSectionChartRelative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.NativeInterface.Sobolev

/-!
# Realized regularity from the same certified cylindrical section

The cylindrical all-strip theorem supplies surjectivity of its certified
weighted section.  The identity continuation face needs regularity in a
realized native chart.  The known chart-to-selection implication runs in the
other direction, so it cannot be used to infer this conclusion.

Here a smaller open neighborhood of zero in the SAME selected section has
the original curved tangent planes, two-sided frame bounds and literal
physical residual.  It therefore gives a realized chart whose map, frame,
section function and derivative are unchanged.  Its original surjectivity
produces the required native regularity at exactly the same weight.  No
index, nonstationarity or second selection is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section CertifiedSection

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "Jets" => CobordismFixedBoundarySpatialJets E W
local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "State" => StripW1p δ planes 4

local instance : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace E := FiniteDimensional.proper ℝ E

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The selected section has the literal original physical residual on every
smaller value ball.  Its tube, full original radius, frames and completed
section function are preserved. -/
theorem certifiedSection_residual_on_valueBall
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    {r : ℝ} (hrS : r ≤ C.S.radius) (hrT : r ≤ T.radius) :
    ∀ b ∈ C.S.core ∩ (C.S.fullBoundedValue ⁻¹' ball 0 r),
      (C.sectionMap b : Point → E) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • C.S.frame b z (stripResidual A (C.S.map b) z) := by
  intro b hb
  obtain ⟨ξ,hξ,hjet⟩ := C.S.core_realized hb.1
  have hMargin (z : Point) (hz : z ∈ closedStrip) : ξ z ∈ ball 0 T.radius := by
    rw [← C.S.fullBoundedValue_smooth ξ b hξ hjet hz]
    apply mem_ball_zero_iff.mpr
    exact (((C.S.fullBoundedValue b).norm_coe_le_norm z).trans_lt
      (mem_ball_zero_iff.mp hb.2)).trans_le hrT
  have hBase : ∀ z ∈ closedStrip, C.zerothResidual (C.background z,0) = 0 := by
    intro z hz
    rw [C.zerothResidual_eq]
    exact C.baseResidual_zero z hz
  have hCore := C.S.spatialSection_smoothCore C.background C.U C.U_open
    C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth
    C.background_mem hBase ξ b (by
        rw [C.S.region_eq_fullBoundedValue_preimage]
        exact ball_subset_ball hrS hb.2) hξ hjet
  filter_upwards [hCore,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
  have hPhysical := C.supportedParameterizedStateResidual_eq_physical
    (fun _ : Unit ↦ A) u.smooth () hZero ξ b (by
        rw [C.S.region_eq_fullBoundedValue_preimage]
        exact ball_subset_ball hrS hb.2) hξ hjet hMargin hz
  rw [C.supportedParameterizedPrincipal_eq_referenceAt (fun _ : Unit ↦ A) ()
      (fun _ ↦ rfl),
    C.supportedParameterizedZerothResidual_eq_referenceAt (fun _ : Unit ↦ A) ()
      (fun _ ↦ rfl)] at hPhysical
  exact hFormula.trans (congrArg (Real.exp (δ * |z.1|) • ·) hPhysical)

set_option maxHeartbeats 8000000 in
/-- The literal original chart has a realized restriction containing its
original zero state.  The returned chart has exactly the original completed
section and derivative, so it may also be used as the reference chart of a
relative section construction. -/
theorem realizedRestriction_of_certifiedSection
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hδ : 0 < δ) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) :
    ∃ r > (0 : ℝ), r ≤ C.S.radius ∧ r ≤ T.radius ∧
      let chart := (C.S.spatialSectionChart C.background C.U C.U_open
        C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth A input output
          ).withRelativeSection input output (C.S.fullBoundedValue ⁻¹' ball 0 r) C.sectionMap
      chart.SectionRealized A input output
          (cobordismFixedBoundary_embeddingBrane j₀)
          (cobordismFixedBoundary_embeddingBrane j₁) ∧
        (0 : State) ∈ chart.core ∧ chart.map 0 = u.map ∧ chart.sectionMap 0 = 0 ∧
        fderiv ℝ chart.sectionMap 0 = C.linearization := by
  obtain ⟨rN,hrN,hrNS,K,hK,hNorm⟩ :=
    T.exists_uniform_weightedFrameNorm hi C.S C.compactTube_eq
  let r := min rN T.radius
  have hr : 0 < r := lt_min hrN T.radius_pos
  have hrS : r ≤ C.S.radius := (min_le_left _ _).trans hrNS
  have hrT : r ≤ T.radius := min_le_right _ _
  let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
  have hU : IsOpen U := isOpen_ball.preimage C.S.fullBoundedValue.continuous
  have hU₀ : (0 : State) ∈ U := by
    change C.S.fullBoundedValue 0 ∈ ball 0 r
    rw [map_zero]
    exact mem_ball_self hr
  have hUS : U ⊆ C.S.region := by
    rw [C.S.region_eq_fullBoundedValue_preimage]
    exact preimage_mono (ball_subset_ball hrS)
  obtain ⟨hLeft,hRight⟩ := cobordismFixedBoundary_originalWeightedTube_sideTangents
    F T h₀ h₁ hδ.le C.S C.compactTube_eq (le_min hrS hrT)
  have hResidual : ∀ b ∈ C.S.core ∩ U,
      (C.sectionMap b : Point → E) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • C.S.frame b z (stripResidual A (C.S.map b) z) :=
    certifiedSection_residual_on_valueBall u T h₀ h₁ hZero C hrS hrT
  let base := C.S.spatialSectionChart C.background C.U C.U_open
    C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth A input output
  let chart := base.withRelativeSection input output U C.sectionMap
  have hReal : chart.SectionRealized A input output
      (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) := by
    refine ⟨hRange₀,hRange₁,by norm_num [NativeInterface.AdmissibleExponent],hδ,
      hU,inter_subset_right,?_,C.section_smooth.mono hUS,?_,?_,?_,?_,
      strip_growing_trace_acceptance δ planes hδ.le,?_,K,hK,?_⟩
    · intro b hb
      exact mem_closure_iff_frequently.2
        ((mem_closure_iff_frequently.1 (C.S.region_subset_closure_core (hUS hb))).and_eventually
          (hU.mem_nhds hb))
    · obtain ⟨value,tube,rad,hRad,hValue,hCore,hTubeSmooth,hMap,hTubeInj⟩ :=
        C.S.tubularChartRealization
      refine ⟨stripComplexJets,stripComplexJets_ae_eq,value,tube,rad,hRad,hValue,
        (fun b hb ↦ hCore b hb.1),hTubeSmooth.mono ?_,
        (fun b hb ↦ hMap b (hUS hb)),(fun b hb ↦ hTubeInj b (hUS hb))⟩
      rintro q ⟨⟨b,hb,hq⟩,hrest⟩
      exact ⟨⟨b,hUS hb,hq⟩,hrest⟩
    · exact fun b hb ↦ ⟨C.S.map_smooth_on_core hb.1,hResidual b hb⟩
    · exact fun b hb ↦ hLeft b hb.1 hb.2
    · exact fun b hb ↦ hRight b hb.1 hb.2
    · intro b hb ξ v hξ hjet z hz
      exact C.S.hasMFDerivAt_map_variation (C.S.core_subset_region hb.1) ξ v hξ hjet z hz
    · intro b hb z hz v
      exact hNorm b (ball_subset_ball (min_le_left _ _) hb) z hz v
  have hZeroSection : C.sectionMap 0 = 0 := by
    exact C.S.spatialSection_zero C.background C.U C.U_open C.principal C.zerothResidual
      C.principal_smooth C.zerothResidual_smooth
  exact ⟨r,hr,hrS,hrT,hReal,⟨C.S.zero_mem_core,hU₀⟩,C.centre,
    hZeroSection,C.section_hasFDerivAt_zero.fderiv⟩

/-- A certified original section with onto derivative yields a realized
native regularity witness.  Restricting its region does not change its
completed section function, derivative, physical maps, frames or weight. -/
theorem actualStripStateRegular_of_certifiedSection
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hδ : 0 < δ) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hOnto : Surjective C.linearization) :
    ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  obtain ⟨r,_hr,_hrS,_hrT,hReal,hCore,hMap,hZeroSection,hDerivative⟩ :=
    realizedRestriction_of_certifiedSection u T h₀ h₁ hRange₀ hRange₁ hi hδ hZero C
  refine ⟨_,hReal,0,hCore,hMap,hZeroSection,?_⟩
  rwa [hDerivative]

end CertifiedSection

section CrossBlock

variable (D : Type) [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "form" => JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel D)) ∞ N₀
    (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel D)) ∞ N₁
    (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData
    (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))}
  {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- A regular cylindrical witness together with the realized native chart
constructed from that very witness.  The original weight certificate,
spatial tube, completed section and derivative all remain explicit. -/
def LevelRegularInOriginalChart (δ : ℝ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) : Prop :=
  ∃ C : CobordismFixedBoundarySpatialSectionData A
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
        (CrossBlock.lower_mem_range D j₀ hRange₀ u)
        (CrossBlock.upper_mem_range D j₁ hRange₁ u)),
    MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).reference C ∧
    Surjective C.linearization ∧
    ∃ ρ > (0 : ℝ), ρ ≤ C.S.radius ∧
      ρ ≤ (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube.radius ∧
      let chart := (C.S.spatialSectionChart C.background C.U C.U_open
        C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth A input output
          ).withRelativeSection input output (C.S.fullBoundedValue ⁻¹' ball 0 ρ) C.sectionMap
      chart.SectionRealized A input output
          (cobordismFixedBoundary_embeddingBrane j₀)
          (cobordismFixedBoundary_embeddingBrane j₁) ∧
        0 ∈ chart.core ∧ chart.map 0 = u.map ∧ chart.sectionMap 0 = 0 ∧
        fderiv ℝ chart.sectionMap 0 = C.linearization

/-- Realize the supplied certified section without choosing a different
weighted family or altering its original certificate. -/
theorem levelRegularInOriginalChart_of_levelRegular
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) {δ : ℝ} (hδ : 0 < δ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hReg : CrossBlock.LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u) :
    LevelRegularInOriginalChart D j₀ j₁ hRange₀ hRange₁ selection δ u := by
  obtain ⟨C,hCertificate,hOnto⟩ := hReg
  exact ⟨C,hCertificate,hOnto,
    realizedRestriction_of_certifiedSection u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)
      hRange₀ hRange₁ (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D)
      hδ hZero C⟩

/-- Every complete pair of chords and every actual solution of the retained
datum has a realized regular restriction of its original certified section.
There is no index restriction, nor an exclusion of stationary strips. -/
theorem allStripsRegular_in_originalCharts
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) {δ : ℝ}
    (hReg : CrossBlock.AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ) :
    ∀ {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output),
      LevelRegularInOriginalChart D j₀ j₁ hRange₀ hRange₁ selection δ u := by
  intro input output u
  exact levelRegularInOriginalChart_of_levelRegular D j₀ j₁ hRange₀ hRange₁
    selection hZero hReg.1 u (hReg.2.2 u)

/-- The cylindrical certificate itself, at its original positive weight,
supplies realized native regularity for every actual strip, stationary
strips included.  This is a construction, not an inversion of the known
realized-chart-to-selection implication. -/
theorem actualStripStateRegular_of_levelRegular
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) {δ : ℝ} (hδ : 0 < δ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hReg : CrossBlock.LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u) :
    ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ u := by
  obtain ⟨C,_hCertificate,hOnto⟩ := hReg
  exact actualStripStateRegular_of_certifiedSection u
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u)
    hRange₀ hRange₁ (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D)
    hδ hZero C hOnto

end CrossBlock

end JainFirst.Unconditional.RelativeIdentityRegularity
