module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
public import JainFirst.Analysis.BoundedOpenComposition
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip

/-!
# Draft: first jets at the original regional readout state

UNCOMPILED SCRATCH DRAFT. This file is outside the contribution and its audit.
The input is the actual finite readout and its geometric data, not bounds on
the frame transition. A fixed regional state uses its own strict norm margin;
there is no replacement state and no reduction of the tube's radius.

The last theorem is applied again with the two readouts interchanged to bound
the reverse transition. Identifying these finite expressions with the actual
geometric frame maps uses the existing `vertical_matches_frame` and
`inverse_matches_frame` proofs and the equality of the represented maps.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Pairwise.NativeReadoutJetDraft

open Floer Analysis NativeSelectedContinuationSection
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds
  stripOpen_ae stripFibreJetField memLp_top_stripFibreJetField_of_bound)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

variable {E A X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

local instance : ProperSpace E := FiniteDimensional.proper ℝ E
local instance : ProperSpace (X × (Point →L[ℝ] X)) :=
  FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

/-- The exact bounded background and the original coordinate's strict norm
margin produce a compact set inside the original injectivity domain. -/
theorem exists_compact_readout_domain
    (R : X × E → A) (χ : Point → X) (ξ : Point →ᵇ E)
    (background : Point →ᵇ (X × (Point →L[ℝ] X)))
    (hJet : ∀ z ∈ closedStrip,
      background z = (χ z, fderivWithin ℝ χ closedStrip z))
    (U : Set (X × (Point →L[ℝ] X)))
    (hBg : background ∈ boundedCompositionDomain U)
    {r : ℝ} (hMargin : ‖ξ‖ < r)
    (hInj : ∀ a ∈ U, ∀ v ∈ ball (0 : E) r,
      Injective (vertical R (a.1, v))) :
    ∃ K : Set (X × E), IsCompact K ∧
      K ⊆ {p | Injective (vertical R p)} ∧
      MapsTo (fun z : Point ↦ (χ z, ξ z)) closedStrip K := by
  let Kχ := Prod.fst '' closure (range background)
  let Kξ := closedBall (0 : E) ‖ξ‖
  have hKχ : IsCompact Kχ :=
    background.isBounded_range.isCompact_closure.image continuous_fst
  refine ⟨Kχ ×ˢ Kξ, hKχ.prod (isCompact_closedBall _ _), ?_, ?_⟩
  · rintro ⟨a, v⟩ ⟨⟨b, hb, rfl⟩, hv⟩
    exact hInj b (hBg hb) v (closedBall_subset_ball hMargin hv)
  · intro z hz
    refine ⟨⟨background z, subset_closure (mem_range_self z), ?_⟩, ?_⟩
    · rw [hJet z hz]
    · rw [mem_closedBall, dist_zero_right]
      exact BoundedContinuousFunction.norm_coe_le_norm ξ z

/-- Implicit differentiation uses the true vertical Gram inverse at the
actual displacement. No coordinate derivative estimate is assumed. -/
theorem fderivWithin_readout_coordinate
    (R : X × E → A) (hR : ContDiff ℝ ∞ R)
    (χ : Point → X) (ξ : Point → E)
    (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    {z : Point} (hz : z ∈ closedStrip)
    (hInj : Injective (vertical R (χ z, ξ z))) :
    fderivWithin ℝ ξ closedStrip z =
      (cobordismFixedBoundary_smoothLeftInverse (vertical R (χ z, ξ z))).comp
        (fderivWithin ℝ (fun w ↦ R (χ w, ξ w)) closedStrip z -
          ((fderiv ℝ R (χ z, ξ z)).comp (ContinuousLinearMap.inl ℝ X E)).comp
            (fderivWithin ℝ χ closedStrip z)) := by
  let q (w : Point) := (χ w, ξ w)
  have hχD := (hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hξD := (hξ.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hD := (((hR.differentiable (by simp) (q z)).hasFDerivAt.comp_hasFDerivWithinAt
    z (hχD.prodMk hξD)).fderivWithin (uniqueDiffOn_closedStrip z hz))
  rw [hD]
  apply ContinuousLinearMap.ext
  intro a
  let dχ := fderivWithin ℝ χ closedStrip z a
  let dξ := fderivWithin ℝ ξ closedStrip z a
  let L := fderiv ℝ R (q z)
  change dξ = cobordismFixedBoundary_smoothLeftInverse (vertical R (q z))
    (L (dχ, dξ) - L (dχ, 0))
  have hAdd : L (dχ, dξ) = L (dχ, 0) + L (0, dξ) := by
    rw [← map_add]
    simp
  rw [hAdd, add_sub_cancel_left]
  exact (cobordismFixedBoundary_smoothLeftInverse_left
    (vertical R (q z)) hInj dξ).symm

/-- Compactness of the original readout domain turns the actual feature
and physical-map derivative bounds into a coordinate derivative bound. -/
theorem exists_readout_coordinate_deriv_bound
    (R : X × E → A) (hR : ContDiff ℝ ∞ R)
    (χ : Point → X) (ξ : Point → E)
    (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    {K : Set (X × E)} (hK : IsCompact K)
    (hInj : K ⊆ {p | Injective (vertical R p)})
    (hRange : MapsTo (fun z : Point ↦ (χ z, ξ z)) closedStrip K)
    (Cχ M : ℝ)
    (hχBound : ∀ z ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip z‖ ≤ Cχ)
    (hMapBound : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w ↦ R (χ w, ξ w)) closedStrip z‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ closedStrip z‖ ≤ C := by
  let H (q : X × E) := (fderiv ℝ R q).comp (ContinuousLinearMap.inl ℝ X E)
  let L (q : X × E) := cobordismFixedBoundary_smoothLeftInverse (vertical R q)
  have hH : ContDiff ℝ ∞ H :=
    ((contDiff_infty_iff_fderiv.1 hR).2.clm_comp contDiff_const)
  have hL : ContDiffOn ℝ ∞ L {p | Injective (vertical R p)} :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      (contDiff_vertical R hR).contDiffOn (fun _ hp ↦ hp)
  obtain ⟨BH, hBH⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨BL, hBL⟩ := hK.exists_bound_of_continuousOn (hL.continuousOn.mono hInj)
  let C := max 0 BL * (max 0 M + max 0 BH * max 0 Cχ)
  refine ⟨C, by dsimp only [C]; positivity, fun z hz ↦ ?_⟩
  have hq := hRange hz
  have hHor : ‖(H (χ z, ξ z)).comp (fderivWithin ℝ χ closedStrip z)‖ ≤
      max 0 BH * max 0 Cχ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hBH _ hq).trans (le_max_right _ _))
        ((hχBound z hz).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
  rw [fderivWithin_readout_coordinate R hR χ ξ hχ hξ hz (hInj hq)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul ((hBL _ hq).trans (le_max_right _ _))
    ((norm_sub_le _ _).trans (add_le_add
      ((hMapBound z hz).trans (le_max_right _ _)) hHor))
    (norm_nonneg _) (le_max_left _ _)

/-- The finite expression for the actual frame change has bounded value and
raw product-rule jet. Interchanging the two original readouts gives the
same statement for the reverse expression. Bounds on either frame, either
inverse, or either coordinate derivative are not assumptions. -/
theorem readout_frameChange_memLp
    (R : X × E → A) (R' : Y × E → A)
    (hR : ContDiff ℝ ∞ R) (hR' : ContDiff ℝ ∞ R')
    (χ : Point → X) (χ' : Point → Y) (ξ η : Point → E)
    (hχ : ContDiffOn ℝ ∞ χ closedStrip) (hχ' : ContDiffOn ℝ ∞ χ' closedStrip)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip) (hη : ContDiffOn ℝ ∞ η closedStrip)
    {K : Set (X × E)} {K' : Set (Y × E)} (hK : IsCompact K) (hK' : IsCompact K')
    (hInj : K ⊆ {p | Injective (vertical R p)})
    (hInj' : K' ⊆ {p | Injective (vertical R' p)})
    (hRange : MapsTo (fun z : Point ↦ (χ z, ξ z)) closedStrip K)
    (hRange' : MapsTo (fun z : Point ↦ (χ' z, η z)) closedStrip K')
    (Cχ Cχ' M M' : ℝ)
    (hχBound : ∀ z ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip z‖ ≤ Cχ)
    (hχBound' : ∀ z ∈ closedStrip, ‖fderivWithin ℝ χ' closedStrip z‖ ≤ Cχ')
    (hMapBound : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w ↦ R (χ w, ξ w)) closedStrip z‖ ≤ M)
    (hMapBound' : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w ↦ R' (χ' w, η w)) closedStrip z‖ ≤ M') :
    let Achange := fun z : Point ↦
      (cobordismFixedBoundary_smoothLeftInverse (vertical R' (χ' z, η z))).comp
        (vertical R (χ z, ξ z))
    ContDiffOn ℝ ∞ Achange closedStrip ∧ MemLp Achange ∞ μ ∧
      MemLp (stripFibreJetField Achange) ∞ μ := by
  dsimp only
  obtain ⟨Cξ, _, hCξ⟩ := exists_readout_coordinate_deriv_bound
    R hR χ ξ hχ hξ hK hInj hRange Cχ M hχBound hMapBound
  obtain ⟨Cη, _, hCη⟩ := exists_readout_coordinate_deriv_bound
    R' hR' χ' η hχ' hη hK' hInj' hRange' Cχ' M' hχBound' hMapBound'
  let Φ (q : (X × E) × (Y × E)) : E →L[ℝ] E :=
    (cobordismFixedBoundary_smoothLeftInverse (vertical R' q.2)).comp (vertical R q.1)
  let U : Set ((X × E) × (Y × E)) :=
    univ ×ˢ {p | Injective (vertical R' p)}
  have hU : IsOpen U := isOpen_univ.prod
    (isOpen_cobordismFixedBoundary_injectiveOperator.preimage (contDiff_vertical R' hR').continuous)
  have hReader : ContDiffOn ℝ ∞
      (fun q : Y × E ↦ cobordismFixedBoundary_smoothLeftInverse (vertical R' q))
      {p | Injective (vertical R' p)} :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      (contDiff_vertical R' hR').contDiffOn (fun _ hp ↦ hp)
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    (hReader.comp contDiff_snd.contDiffOn (fun _ h ↦ h.2)).clm_comp
      (((contDiff_vertical R hR).comp contDiff_fst).contDiffOn)
  have hKU : K ×ˢ K' ⊆ U := fun _ h ↦ ⟨mem_univ _, hInj' h.2⟩
  obtain ⟨BV, hBV⟩ := (hK.prod hK').exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
  obtain ⟨BD, hBD⟩ := (hK.prod hK').exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  let D := max (max Cχ Cξ) (max Cχ' Cη)
  let B := max BV (max 0 BD * D)
  let q (z : Point) : (X × E) × (Y × E) := ((χ z, ξ z), (χ' z, η z))
  have hRangeQ : MapsTo q closedStrip (K ×ˢ K') := fun _ hz ↦ ⟨hRange hz, hRange' hz⟩
  have hqSmooth : ContDiffOn ℝ ∞ q closedStrip := (hχ.prodMk hξ).prodMk (hχ'.prodMk hη)
  have hSmooth : ContDiffOn ℝ ∞ (Φ ∘ q) closedStrip :=
    hΦ.comp hqSmooth (fun _ hz ↦ hKU (hRangeQ hz))
  have hBound : ∀ z ∈ closedStrip,
      ‖Φ (q z)‖ ≤ B ∧ ‖fderivWithin ℝ (Φ ∘ q) closedStrip z‖ ≤ B := by
    intro z hz
    have hq := hRangeQ hz
    refine ⟨(hBV _ hq).trans (le_max_left _ _), ?_⟩
    let dq := ((fderivWithin ℝ χ closedStrip z).prod (fderivWithin ℝ ξ closedStrip z)).prod
      ((fderivWithin ℝ χ' closedStrip z).prod (fderivWithin ℝ η closedStrip z))
    have hqD : HasFDerivWithinAt q dq closedStrip z :=
      (((hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt).prodMk
        ((hξ.differentiableOn (by simp) z hz).hasFDerivWithinAt)).prodMk
      (((hχ'.differentiableOn (by simp) z hz).hasFDerivWithinAt).prodMk
        ((hη.differentiableOn (by simp) z hz).hasFDerivWithinAt))
    have hDq : ‖dq‖ ≤ D := by
      dsimp only [dq, D]
      simp only [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      exact max_le_max (max_le_max (hχBound z hz) (hCξ z hz))
        (max_le_max (hχBound' z hz) (hCη z hz))
    have hΦD := ((hΦ.differentiableOn (by simp) (q z) (hKU hq)).differentiableAt
      (hU.mem_nhds (hKU hq))).hasFDerivAt
    rw [(hΦD.comp_hasFDerivWithinAt z hqD).fderivWithin (uniqueDiffOn_closedStrip z hz)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ((hBD _ hq).trans (le_max_right _ _)) hDq (norm_nonneg _)
        (le_max_left _ _)).trans (le_max_right _ _))
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOC : openStrip ⊆ closedStrip := fun _ h ↦ Ioo_subset_Icc_self h
  have hOne : ContDiffOn ℝ 1 (Φ ∘ q) openStrip := (hSmooth.of_le (by simp)).mono hOC
  change ContDiffOn ℝ ∞ (Φ ∘ q) closedStrip ∧ MemLp (Φ ∘ q) ∞ μ ∧
    MemLp (stripFibreJetField (Φ ∘ q)) ∞ μ
  refine ⟨hSmooth, ?_, memLp_top_stripFibreJetField_of_bound (Φ ∘ q) hOne (B + B) ?_⟩
  · apply memLp_top_of_bound (hOne.continuousOn.aestronglyMeasurable hOpen.measurableSet) B
    filter_upwards [stripOpen_ae] with z hz
    exact (hBound z (hOC hz)).1
  · intro z hz
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact add_le_add (hBound z (hOC hz)).1 (hBound z (hOC hz)).2

end JainFirst.Pairwise.NativeReadoutJetDraft
