module

public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointLocalRegularity
public import JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.NativeInterface.V2.Strips

/-! Regularity on the original weighted chart transfers to the literally
represented native strip. The original tube, branes and state are retained. -/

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
local instance normedRealizationFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local instance normedJointRealizationFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance normedJointRealizationFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance normedJointRealizationJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance normedJointRealizationJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

local instance normedJointRealizationFiniteMaps : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
local instance normedJointRealizationFiniteFeaturesMap : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance normedJointRealizationProperJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance normedJointRealizationProperModel : ProperSpace E := FiniteDimensional.proper ℝ E

namespace CobordismFixedBoundaryNormedJointSection

variable {B : Λ → StripData form} {a₀ : Λ}
variable {paramSection : Λ → StripLp (E := E) 4}
variable {paramDerivative : Λ →L[ℝ] StripLp (E := E) 4}
variable
  {K : Set (ℝ × M)} {margin : ℝ} (J : CobordismFixedBoundaryNormedJointSection u C B a₀ paramSection paramDerivative K margin)

local notation "Ref" => C.S.spatialSectionChart C.background C.U C.U_open
  C.principal C.zerothResidual C.principal_smooth C.zerothResidual_smooth A input output
local notation "Slice" => (C.S.fullBoundedValue ⁻¹' ball 0 J.radius)

/-- The regular represented solution has a realized native full-state
witness at its actual datum. Only the residual slot is replaced by the
fixed-parameter slice of the same original joint section. -/
theorem actualStripStateRegular_of_surjectiveSlice
    (lower upper : BraneData I M)
    (_hRef : (Ref).SectionRealized A input output lower upper)
    {a : Λ} {input' output' : HamiltonianChord (B a) L₀ L₁} (v : Strip (B a) input' output')
    {b : State} (hb : b ∈ C.S.core ∩ Slice) (hMap : C.S.map b = v.map)
    (hOnto : Surjective (fderiv ℝ (fun x ↦ J.sectionMap (x,a)) b)) :
    ActualStripStateRegular lower upper δ v := by
  let c := Ref
  let f : State → Range := fun x ↦ J.sectionMap (x,a)
  let d := c.withRelativeSection input' output' Slice f
  have hSmooth : ContDiffOn ℝ ∞ f Slice :=
    J.joint_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hx,mem_univ _⟩)
  have hRes : ∀ x ∈ c.core ∩ Slice, (f x : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • c.frame x z (stripResidual (B a) (c.map x) z) := by
    intro x hx
    obtain ⟨ξ,hξ,hjet⟩ := C.S.core_realized hx.1
    exact J.actual_smooth_residual x hx.2 ξ hξ hjet a
  have hReal := c.withRelativeSection_realized input' output' lower upper
    _hRef Slice J.open_slice J.slice_subset_region f hSmooth hRes
  have hZero : f b = 0 := by
    apply Lp.ext
    filter_upwards [hRes b hb,Lp.coeFn_zero E 4 μ,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hq h0 hz
    rw [hq]
    change Real.exp (δ * |z.1|) • (C.S.frame b z) (stripResidual (B a) (C.S.map b) z) = _
    have hNative : stripResidual (B a) v.map z = 0 := v.equation z hz
    rw [hMap,hNative,map_zero,smul_zero,h0]
    rfl
  unfold ActualStripStateRegular
  exact ⟨d,hReal,b,hb,hMap,hZero,hOnto⟩

variable [CompleteSpace Λ]

/-- On one original joint neighborhood, every literally represented smooth
native strip has an onto realized state derivative away from a single
closed nowhere-dense set of Hilbert parameters. Coverage is not claimed:
membership in the geometrically retained chart is an explicit hypothesis. -/
theorem exists_actualStripStateRegular_on_localRepresentations
    (lower upper : BraneData I M)
    (_hRef : (Ref).SectionRealized A input output lower upper)
    (_hFred : C.linearization.IsFredholm) (_hOn : Surjective (C.linearization.coprod paramDerivative)) :
    ∃ V : Set Domain, IsOpen V ∧ ((0 : State), a₀) ∈ V ∧
      ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ {a : Λ} {input' output' : HamiltonianChord (B a) L₀ L₁} (v : Strip (B a) input' output')
          {b : State}, (b,a) ∈ V → a ∉ Bad →
          b ∈ C.S.core ∩ Slice → C.S.map b = v.map → ActualStripStateRegular lower upper δ v := by
  obtain ⟨V,hV,h₀,Bad,hBc,hBd,hRegular⟩ :=
    J.exists_localRegularParameters_on_representedStrips _hFred _hOn
  refine ⟨V,hV,h₀,Bad,hBc,hBd,?_⟩
  intro a i' o' v b hq hGood hb hMap
  obtain ⟨ξ,hξ,hjet⟩ := C.S.core_realized hb.1
  apply J.actualStripStateRegular_of_surjectiveSlice lower upper _hRef v hb hMap
  exact hRegular (b,a) hq hGood ξ hξ hjet (fun z hz ↦ by
    change stripResidual (B a) (C.S.map b) z = 0
    rw [hMap]
    exact v.equation z hz)

end CobordismFixedBoundaryNormedJointSection

end JainFirst.Pairwise
