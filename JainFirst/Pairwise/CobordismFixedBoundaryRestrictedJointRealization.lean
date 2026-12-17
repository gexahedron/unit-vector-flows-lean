module

public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointRealization
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.Sobolev

/-! Restrict the original chart directly using the actual joint residual.
Exact curved side tangents and frame bounds on that smaller spatial ball
suffice; no initial realized full-size chart is required. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance restrictedPhysicalRealizationFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {u : Strip A input output}
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {C : CobordismFixedBoundarySpatialSectionData A T δ planes}
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

local notation "State" => StripW1p δ planes 4
local notation "Range" => StripLp (E := E) 4

local notation "Domain" => State × Λ


local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance restrictedJointPhysicalRealizationFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance restrictedJointPhysicalRealizationFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance restrictedJointPhysicalRealizationJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance restrictedJointPhysicalRealizationJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

local instance restrictedJointPhysicalRealizationFiniteMaps : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance restrictedJointPhysicalRealizationFiniteFeaturesMap : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance restrictedJointPhysicalRealizationProperJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance restrictedJointPhysicalRealizationProperModel : ProperSpace E := FiniteDimensional.proper ℝ E

namespace CobordismFixedBoundaryNormedJointSection

variable {B : Λ → StripData form} {a₀ : Λ}
variable {paramSection : Λ → StripLp (E := E) 4}
variable {paramDerivative : Λ →L[ℝ] StripLp (E := E) 4}
variable
  {K : Set (ℝ × M)} {margin : ℝ} (J : CobordismFixedBoundaryNormedJointSection u C B a₀ paramSection paramDerivative K margin)

local notation "Ref" => C.S.spatialSectionChart C.background C.U C.U_open
  C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth A input output
local notation "Slice" => (C.S.fullBoundedValue ⁻¹' ball 0 J.radius)

/-- The selected parameter has a realized original state chart on any
smaller open value ball carrying the physical tangent and norm bounds.
The smooth-core weighted residual is the literal nonlinear joint section. -/
theorem restrictedSectionRealized
    {a : Λ} (input' output' : HamiltonianChord (B a) L₀ L₁)
    (lower upper : BraneData I M) (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hδ : 0 < δ) {r : ℝ} (hr : r ≤ J.radius)
    (hLeft : ∀ b ∈ C.S.core, C.S.fullBoundedValue b ∈ ball 0 r →
      ∀ s v, C.S.frame b (s,0) v ∈ planes false s ↔
        lower.TangentAt (stripMap (C.S.map b) (s,0)) v)
    (hRight : ∀ b ∈ C.S.core, C.S.fullBoundedValue b ∈ ball 0 r →
      ∀ s v, C.S.frame b (s,1) v ∈ planes true s ↔
        upper.TangentAt (stripMap (C.S.map b) (s,1)) v)
    (hNorm : ∃ K : ℝ, 0 < K ∧ ∀ b, C.S.fullBoundedValue b ∈ ball 0 r →
      ∀ w ∈ closedStrip, ∀ v,
        ‖C.S.frame b w v‖ ≤ K * ‖tangentSpaceCastModel I (stripMap (C.S.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (C.S.map b) w) v‖ ≤ K * ‖C.S.frame b w v‖) :
    let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
    let f : State → Range := fun b ↦ J.sectionMap (b,a)
    ((Ref).withRelativeSection input' output' U f).SectionRealized (B a) input' output' lower upper := by
  let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
  let f : State → Range := fun b ↦ J.sectionMap (b,a)
  have hU : IsOpen U := isOpen_ball.preimage C.S.fullBoundedValue.continuous
  have hUJ : U ⊆ Slice := fun _ hb ↦ ball_subset_ball hr hb
  have hUS : U ⊆ C.S.region := hUJ.trans J.slice_subset_region
  have hSmooth : ContDiffOn ℝ ∞ f U :=
    J.joint_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hUJ hx,mem_univ _⟩)
  obtain ⟨K,hK,hB⟩ := hNorm
  change (((Ref).withRelativeSection input' output' U f).SectionRealized
    (B a) input' output' lower upper)
  refine ⟨hL₀,hL₁,by norm_num [NativeInterface.AdmissibleExponent],hδ,hU,inter_subset_right,?_,hSmooth,?_,?_ ,?_,?_ ,
    strip_growing_trace_acceptance δ planes hδ.le,?_,K,hK,hB⟩
  · intro b hb
    exact mem_closure_iff_frequently.2
      ((mem_closure_iff_frequently.1 (C.S.region_subset_closure_core (hUS hb))).and_eventually (hU.mem_nhds hb))
  · obtain ⟨value,tube,rad,hRad,hValue,hCore,hTubeSmooth,hMap,hTubeInj⟩ := C.S.tubularChartRealization
    refine ⟨stripComplexJets,stripComplexJets_ae_eq,
      value,tube,rad,hRad,hValue,(fun b hb ↦ hCore b hb.1),
      hTubeSmooth.mono ?_,(fun b hb ↦ hMap b (hUS hb)),(fun b hb ↦ hTubeInj b (hUS hb))⟩
    rintro q ⟨⟨b,hb,hq⟩,hrest⟩
    exact ⟨⟨b,hUS hb,hq⟩,hrest⟩
  · intro b hb
    obtain ⟨ξ,hξ,hjet⟩ := C.S.core_realized hb.1
    exact ⟨C.S.map_smooth_on_core hb.1,J.actual_smooth_residual b (hUJ hb.2) ξ hξ hjet a⟩
  · exact fun b hb ↦ hLeft b hb.1 hb.2
  · exact fun b hb ↦ hRight b hb.1 hb.2
  · intro b hb ξ v hξ hjet w hw
    exact C.S.hasMFDerivAt_map_variation (C.S.core_subset_region hb.1) ξ v hξ hjet w hw

variable [CompleteSpace Λ]

/-- Outside one local exceptional set every native smooth strip recovered
in the smaller original ball is regular in a fully realized chart of the
actual datum. -/
theorem exists_actualRegular_on_restrictedRepresentations
    (lower upper : BraneData I M) (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hδ : 0 < δ) {r : ℝ} (hr : r ≤ J.radius)
    (hLeft : ∀ b ∈ C.S.core, C.S.fullBoundedValue b ∈ ball 0 r →
      ∀ s v, C.S.frame b (s,0) v ∈ planes false s ↔
        lower.TangentAt (stripMap (C.S.map b) (s,0)) v)
    (hRight : ∀ b ∈ C.S.core, C.S.fullBoundedValue b ∈ ball 0 r →
      ∀ s v, C.S.frame b (s,1) v ∈ planes true s ↔
        upper.TangentAt (stripMap (C.S.map b) (s,1)) v)
    (hNorm : ∃ K : ℝ, 0 < K ∧ ∀ b, C.S.fullBoundedValue b ∈ ball 0 r →
      ∀ w ∈ closedStrip, ∀ v,
        ‖C.S.frame b w v‖ ≤ K * ‖tangentSpaceCastModel I (stripMap (C.S.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (C.S.map b) w) v‖ ≤ K * ‖C.S.frame b w v‖)
    (hFred : C.linearization.IsFredholm)
    (hOn : Surjective (C.linearization.coprod paramDerivative)) :
    let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
    ∃ V : Set Domain, IsOpen V ∧ ((0 : State), a₀) ∈ V ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
      ∀ {a : Λ} {l k : HamiltonianChord (B a) L₀ L₁} (v : Strip (B a) l k)
        {b : State}, (b,a) ∈ V → a ∉ Bad →
        b ∈ C.S.core ∩ U → C.S.map b = v.map → ActualStripStateRegular lower upper δ v := by
  let U : Set State := C.S.fullBoundedValue ⁻¹' ball 0 r
  have hUJ : U ⊆ Slice := fun _ hb ↦ ball_subset_ball hr hb
  obtain ⟨V,hV,h₀,_,Bad,hBad,hSparse,hReg⟩ := J.exists_localRegularParameters hFred hOn
  refine ⟨V,hV,h₀,Bad,hBad,hSparse,?_⟩
  intro a l k v b hv hGood hb hMap
  let f : State → Range := fun c ↦ J.sectionMap (c,a)
  let d := (Ref).withRelativeSection l k U f
  have hReal := J.restrictedSectionRealized l k lower upper hL₀ hL₁ hδ hr hLeft hRight hNorm
  have hZero : J.sectionMap (b,a) = 0 := by
    obtain ⟨ξ, hξ, hjet⟩ := C.S.core_realized hb.1
    apply Lp.ext
    filter_upwards [J.actual_smooth_residual b (hUJ hb.2) ξ hξ hjet a,
      Lp.coeFn_zero E 4 μ, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hq h0 hz
    rw [hq]
    have hNative : stripResidual (B a) v.map z = 0 := v.equation z hz
    rw [hMap,hNative,map_zero,smul_zero,h0]
    rfl
  unfold ActualStripStateRegular
  exact ⟨d,hReal,b,hb,hMap,hZero,hReg (b,a) hv hZero hGood⟩

end CobordismFixedBoundaryNormedJointSection

end JainFirst.Pairwise
