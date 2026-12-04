module

public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameChange
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip

/-!
# Bounded jet symbols of the mixed-stage frame change (package T1)

Mixed-stage analogue of `RoundGraphSpatialFrameJetBound.lean`. Compact control of the two
feature–coordinate pairs, the two true jet backgrounds (which bound the derivatives of the two
feature maps) and bounded derivatives of the two coordinates bound the frame change and its
derivative on the closed strip (`exists_mixedStageCompatibleCoreSpatialFrameChange_firstJet_bound`);
hence it is a bounded smooth multiplier with bounded raw jet field
(`mixedStageCompatibleCoreSpatialFrameChange_memLp`), the shape of the fields `smooth`,
`valueBound`, `jetBound` of `StripFibreMap`.
-/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripOpen_ae
  uniqueDiffOn_closedStrip memLp_top_stripFibreJetField_of_bound)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m m' : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))
  (T' : StripProductTransport (m'.straightened axes))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Q" => (RoundGraphSpatialFeature E × Fibre)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "χ'" => mixedStageCompatibleCoreSpatialFeatureMap G axes m' T'
local notation "dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m'
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable (ξ η : ℝ × ℝ → Dart E → EuclideanSpace ℝ (Fin 2))

local notation "M" => mixedStageCompatibleCoreSpatialFrameChange G φ axes m m' T T' ξ η

/-- Compact control of the two feature–coordinate pairs bounds the frame change and its
derivative. The two true jet backgrounds supply the first derivatives of the two feature maps. -/
theorem exists_mixedStageCompatibleCoreSpatialFrameChange_firstJet_bound
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (background background' : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z)
    (hJet' : ∀ z ∈ Floer.closedStrip,
      background' z = mixedStageCompatibleCoreSpatialJetAt G axes m' T' z)
    {K K' : Set Q} (hK : IsCompact K) (hK' : IsCompact K') (hDom : K' ⊆ dom)
    (hRange : MapsTo (fun z : Point ↦ (χ z, ξ z)) Floer.closedStrip K)
    (hRange' : MapsTo (fun z : Point ↦ (χ' z, η z)) Floer.closedStrip K')
    (hξBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ ξ Floer.closedStrip z‖ ≤ C)
    (hηBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ η Floer.closedStrip z‖ ≤ C) :
    ∃ B : ℝ, ∀ z ∈ Floer.closedStrip,
      ‖M z‖ ≤ B ∧ ‖fderivWithin ℝ M Floer.closedStrip z‖ ≤ B := by
  obtain ⟨Cξ, _, hCξ⟩ := hξBound
  obtain ⟨Cη, _, hCη⟩ := hηBound
  let Φ (q : Q × Q) : Fibre →L[ℝ] Fibre :=
    (mixedStageCompatibleCoreSpatialRead G φ axes m' q.2).comp
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes m) q.1)
  let U : Set (Q × Q) := univ ×ˢ dom
  have hU : IsOpen U :=
    isOpen_univ.prod (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m')
  have hsnd : MapsTo (Prod.snd : Q × Q → Q) U dom := fun _ h ↦ h.2
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes m').comp
      contDiff_snd.contDiffOn hsnd).clm_comp
        ((contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes m).comp contDiff_fst).contDiffOn
  have hKU : K ×ˢ K' ⊆ U := fun _ h ↦ ⟨mem_univ _, hDom h.2⟩
  have hKK := hK.prod hK'
  obtain ⟨A, hA⟩ := hKK.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
  obtain ⟨L, hL⟩ := hKK.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  let D := max (max (2 * ‖background‖) Cξ) (max (2 * ‖background'‖) Cη)
  let B := max A (max 0 L * D)
  let q (z : Point) : Q × Q := ((χ z, ξ z), (χ' z, η z))
  refine ⟨B, fun z hz ↦ ?_⟩
  have hq : q z ∈ K ×ˢ K' := ⟨hRange hz, hRange' hz⟩
  refine ⟨(hA _ hq).trans (le_max_left _ _), ?_⟩
  let dq := ((fderivWithin ℝ χ Floer.closedStrip z).prod
      (fderivWithin ℝ ξ Floer.closedStrip z)).prod
    ((fderivWithin ℝ χ' Floer.closedStrip z).prod (fderivWithin ℝ η Floer.closedStrip z))
  have hd (f : Point → Fibre) (h : ContDiffOn ℝ ∞ f Floer.closedStrip) :=
    ((h.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  have hχ := ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).differentiableOn
    (by simp) z hz).hasFDerivWithinAt
  have hχ' := ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m' T').differentiableOn
    (by simp) z hz).hasFDerivWithinAt
  have hqD : HasFDerivWithinAt q dq Floer.closedStrip z :=
    (hχ.prodMk (hd ξ hξ)).prodMk (hχ'.prodMk (hd η hη))
  have hDq : ‖dq‖ ≤ D := by
    dsimp only [dq, D]
    simp only [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max
      (max_le_max (norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m T
        background hJet hz) (hCξ z hz))
      (max_le_max (norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m' T'
        background' hJet' hz) (hCη z hz))
  have hΦD := ((hΦ.differentiableOn (by simp) (q z) (hKU hq)).differentiableAt
    (hU.mem_nhds (hKU hq))).hasFDerivAt
  have hD := (hΦD.comp_hasFDerivWithinAt z hqD).fderivWithin (uniqueDiffOn_closedStrip z hz)
  change ‖fderivWithin ℝ (Φ ∘ q) Floer.closedStrip z‖ ≤ B
  rw [hD]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul ((hL _ hq).trans (le_max_right _ _)) hDq (norm_nonneg _) (le_max_left _ _)).trans
      (le_max_right _ _))

/-- The frame change is a bounded smooth value multiplier with bounded product-rule raw jet on the
open strip measure: the fields `smooth`, `valueBound`, `jetBound` of `StripFibreMap`. -/
theorem mixedStageCompatibleCoreSpatialFrameChange_memLp
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hη : ContDiffOn ℝ ∞ η Floer.closedStrip)
    (background background' : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip,
      background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z)
    (hJet' : ∀ z ∈ Floer.closedStrip,
      background' z = mixedStageCompatibleCoreSpatialJetAt G axes m' T' z)
    {K K' : Set Q} (hK : IsCompact K) (hK' : IsCompact K') (hDom : K' ⊆ dom)
    (hRange : MapsTo (fun z : Point ↦ (χ z, ξ z)) Floer.closedStrip K)
    (hRange' : MapsTo (fun z : Point ↦ (χ' z, η z)) Floer.closedStrip K')
    (hξBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ ξ Floer.closedStrip z‖ ≤ C)
    (hηBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ η Floer.closedStrip z‖ ≤ C) :
    ContDiffOn ℝ ∞ M Floer.closedStrip ∧ MemLp M ∞ μ ∧ MemLp (stripFibreJetField M) ∞ μ := by
  have hSmooth := contDiffOn_mixedStageCompatibleCoreSpatialFrameChange G φ axes m m' T T' ξ η hξ hη
    (fun _ hz ↦ hDom (hRange' hz))
  obtain ⟨B, hB⟩ := exists_mixedStageCompatibleCoreSpatialFrameChange_firstJet_bound
    G φ axes m m' T T' ξ η hξ hη background background' hJet hJet' hK hK' hDom hRange hRange'
    hξBound hηBound
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hOC : Floer.openStrip ⊆ Floer.closedStrip := fun _ h ↦ Ioo_subset_Icc_self h
  have hOne : ContDiffOn ℝ 1 M Floer.openStrip := (hSmooth.of_le (by simp)).mono hOC
  refine ⟨hSmooth, ?_, memLp_top_stripFibreJetField_of_bound M hOne (B + B) ?_⟩
  · apply memLp_top_of_bound (hOne.continuousOn.aestronglyMeasurable hOpen.measurableSet) B
    filter_upwards [stripOpen_ae] with z hz
    exact (hB z (hOC hz)).1
  · intro z hz
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact add_le_add (hB z (hOC hz)).1 (hB z (hOC hz)).2

end JainFirst.Unconditional.StageRegularity
