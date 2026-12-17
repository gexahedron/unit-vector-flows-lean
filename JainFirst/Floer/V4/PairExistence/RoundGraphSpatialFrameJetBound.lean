module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFrameChange
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryEstimate
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip

/-! Bounded raw jet symbols of the actual geometric frame transition. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripOpen_ae
  uniqueDiffOn_closedStrip memLp_top_stripFibreJetField_of_bound)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u v : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  (T' : StripProductTransport (heightGraphStripStraightenedMap G X Y φ v))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Q" => (RoundGraphSpatialFeature E × Fibre)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "χ'" => roundGraphSpatialFeatureMap G φ v T'
local notation "dom" => roundGraphSpatialCoefficientDomain G φ v
local notation "μ" => (volume.restrict openStrip : Measure Point)

variable (ξ η : ℝ × ℝ → Dart E → EuclideanSpace ℝ (Fin 2))

local notation "M" => roundGraphSpatialFrameChange G φ u v T T' ξ η

/-- Compact control of the actual feature-coordinate pairs bounds the
frame change and its derivative. The two feature backgrounds supply the
actual first derivatives of their compactified feature maps. -/
theorem exists_roundGraphSpatialFrameChange_firstJet_bound
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) (hη : ContDiffOn ℝ ∞ η closedStrip)
    (background background' : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u T z)
    (hJet' : ∀ z ∈ closedStrip, background' z = roundGraphSpatialJetAt G φ v T' z)
    {K K' : Set Q} (hK : IsCompact K) (hK' : IsCompact K') (hDom : K' ⊆ dom)
    (hRange : MapsTo (fun z : Point ↦ (χ z, ξ z)) closedStrip K)
    (hRange' : MapsTo (fun z : Point ↦ (χ' z, η z)) closedStrip K')
    (hξBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ closedStrip z‖ ≤ C)
    (hηBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ η closedStrip z‖ ≤ C) :
    ∃ B : ℝ, ∀ z ∈ closedStrip, ‖M z‖ ≤ B ∧ ‖fderivWithin ℝ M closedStrip z‖ ≤ B := by
  obtain ⟨Cξ, _, hCξ⟩ := hξBound
  obtain ⟨Cη, _, hCη⟩ := hηBound
  let Φ (q : Q × Q) : Fibre →L[ℝ] Fibre :=
    (roundGraphSpatialRead G φ v q.2).comp (fiberDerivative (roundGraphSpatialAmbient G φ u) q.1)
  let U : Set (Q × Q) := univ ×ˢ dom
  have hU : IsOpen U := isOpen_univ.prod (isOpen_roundGraphSpatialCoefficientDomain G φ v)
  have hsnd : MapsTo (Prod.snd : Q × Q → Q) U dom := fun _ h ↦ h.2
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    ((contDiffOn_roundGraphSpatialRead G φ v).comp contDiff_snd.contDiffOn hsnd).clm_comp
        ((contDiff_roundGraphSpatialVertical G φ u).comp contDiff_fst).contDiffOn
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
  let dq := ((fderivWithin ℝ χ closedStrip z).prod (fderivWithin ℝ ξ closedStrip z)).prod
    ((fderivWithin ℝ χ' closedStrip z).prod (fderivWithin ℝ η closedStrip z))
  have hd (f : Point → Fibre) (h : ContDiffOn ℝ ∞ f closedStrip) :=
    ((h.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  have hχ := ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).differentiableOn
    (by simp) z hz).hasFDerivWithinAt
  have hχ' := ((contDiffOn_roundGraphSpatialFeatureMap G φ v T').differentiableOn
    (by simp) z hz).hasFDerivWithinAt
  have hqD : HasFDerivWithinAt q dq closedStrip z :=
    (hχ.prodMk (hd ξ hξ)).prodMk (hχ'.prodMk (hd η hη))
  have hDq : ‖dq‖ ≤ D := by
    dsimp only [dq, D]
    simp only [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max
      (max_le_max (norm_fderivWithin_roundGraphSpatialFeatureMap_le G φ u T background hJet hz) (hCξ z hz))
      (max_le_max (norm_fderivWithin_roundGraphSpatialFeatureMap_le G φ v T' background' hJet' hz)
        (hCη z hz))
  have hΦD := ((hΦ.differentiableOn (by simp) (q z) (hKU hq)).differentiableAt
    (hU.mem_nhds (hKU hq))).hasFDerivAt
  have hD := (hΦD.comp_hasFDerivWithinAt z hqD).fderivWithin (uniqueDiffOn_closedStrip z hz)
  change ‖fderivWithin ℝ (Φ ∘ q) closedStrip z‖ ≤ B
  rw [hD]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul ((hL _ hq).trans (le_max_right _ _)) hDq (norm_nonneg _) (le_max_left _ _)).trans
      (le_max_right _ _))

/-- The actual frame change is a bounded value multiplier with bounded
product-rule raw jet on the original strip measure. -/
theorem roundGraphSpatialFrameChange_memLp
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) (hη : ContDiffOn ℝ ∞ η closedStrip)
    (background background' : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u T z)
    (hJet' : ∀ z ∈ closedStrip, background' z = roundGraphSpatialJetAt G φ v T' z)
    {K K' : Set Q} (hK : IsCompact K) (hK' : IsCompact K') (hDom : K' ⊆ dom)
    (hRange : MapsTo (fun z : Point ↦ (χ z, ξ z)) closedStrip K)
    (hRange' : MapsTo (fun z : Point ↦ (χ' z, η z)) closedStrip K')
    (hξBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ closedStrip z‖ ≤ C)
    (hηBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ η closedStrip z‖ ≤ C) :
    ContDiffOn ℝ ∞ M closedStrip ∧ MemLp M ∞ μ ∧ MemLp (stripFibreJetField M) ∞ μ := by
  have hSmooth := contDiffOn_roundGraphSpatialFrameChange G φ u v T T' ξ η hξ hη
    (fun _ hz ↦ hDom (hRange' hz))
  obtain ⟨B, hB⟩ := exists_roundGraphSpatialFrameChange_firstJet_bound G φ u v T T' ξ η hξ hη
    background background' hJet hJet' hK hK' hDom hRange hRange' hξBound hηBound
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOC : openStrip ⊆ closedStrip := fun _ h ↦ Ioo_subset_Icc_self h
  have hOne : ContDiffOn ℝ 1 M openStrip := (hSmooth.of_le (by simp)).mono hOC
  refine ⟨hSmooth, ?_, memLp_top_stripFibreJetField_of_bound M hOne (B + B) ?_⟩
  · apply memLp_top_of_bound (hOne.continuousOn.aestronglyMeasurable hOpen.measurableSet) B
    filter_upwards [stripOpen_ae] with z hz
    exact (hB z (hOC hz)).1
  · intro z hz
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact add_le_add (hB z (hOC hz)).1 (hB z (hOC hz)).2

end JainFirst.Floer.V4
