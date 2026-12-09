module

public import JainFirst.Native.BlockF2FibrePartition
public import JainFirst.Native.BlockF2FibreFieldDefect
public import JainFirst.Native.BlockF2FiniteParametrix
public import JainFirst.Native.BlockF2CornerStripInverse
import all JainFirst.Native.BlockF2Operator
import all JainFirst.Native.BlockF2FibrePartition
import all JainFirst.NativeInterface.V2.Strips

/-!
# A parametrix on the moving-plane weighted strip

The local inverses are the actual constant block-corner inverses. Localized
frame maps enter through their ordinary fibre data, with explicit decay of the
zeroth-order product-rule defects.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal NNReal

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Pcorner" c => (fun (side : Bool) (_ : ℝ) ↦
  ite (side = true) (upperCornerPlane c) (lowerCornerPlane c))
/-- The limiting principal endomorphism, constant over the strip model. -/
@[expose] def cornerPrincipalField {t : ℝ} (c : Corner t) (_ : Point) : Endomorphism :=
  (cornerStructure c).toLinearMap.toContinuousLinearMap

/-- Ordinary geometric data for one localized comparison to an actual block corner.
For a compact-core patch, compact support of the correction provides its decay. -/
structure BlockStripCornerPatch {t : ℝ} (P : PlaneField)
    (J S : Point → Endomorphism) where
  /-- The existing transverse model used by this patch. -/
  corner : Corner t
  /-- The cutoff and fibre change from the strip to the model. -/
  intoModel : BlockStripFibreMap P (Pcorner corner)
  /-- The cutoff and inverse fibre change back to the strip. -/
  outOfModel : BlockStripFibreMap (Pcorner corner) P
  /-- Principal-part equality on the support of the map into the model. -/
  intoPrincipal : ∀ᵐ z ∂μStrip, ∀ v, cornerPrincipalField corner z (intoModel.toFun z v) =
    intoModel.toFun z (J z v)
  /-- Principal-part equality on the support of the map out of the model. -/
  outPrincipal : ∀ᵐ z ∂μStrip, ∀ v, J z (outOfModel.toFun z v) =
    outOfModel.toFun z (cornerPrincipalField corner z v)
  /-- The coefficient of the product-rule defect into the model is bounded. -/
  intoBound : MemLp (stripFibreCRCorrection intoModel.toFun (cornerPrincipalField corner) S 0) ∞ μStrip
  /-- The coefficient of the product-rule defect out of the model is bounded. -/
  outBound : MemLp (stripFibreCRCorrection outOfModel.toFun J 0 S) ∞ μStrip
  /-- The coefficient of the defect into the model decays along both tails. -/
  intoDecay : ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂μStrip,
    ‖stripFibreCRCorrection intoModel.toFun (cornerPrincipalField corner) S 0 z‖ ≤ C * Real.exp (-κ * |z.1|)
  /-- The coefficient of the defect out of the model decays along both tails. -/
  outDecay : ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂μStrip,
    ‖stripFibreCRCorrection outOfModel.toFun J 0 S z‖ ≤ C * Real.exp (-κ * |z.1|)

private theorem cornerDbarField_formula {t : ℝ} (c : Corner t) :
    ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      cornerDbarField c z q = q.2.1 + cornerPrincipalField c z q.2.2 + (0 : Point → Endomorphism) z q.1 := by
  filter_upwards [(cornerDbarMemLp c).coeFn_toLp] with z hz
  intro q
  change cornerDbarField c z = cornerDbarCoefficient c at hz
  rw [hz, cornerDbarCoefficient_apply]
  simp only [Pi.zero_apply, zero_apply, add_zero, cornerPrincipalField, LinearMap.coe_toContinuousLinearMap']

namespace BlockStripCornerPatch

variable {t : ℝ} {P : PlaneField} {J S : Point → Endomorphism}

private theorem compact_intoModel (F : BlockStripCornerPatch (t := t) P J S)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1) :
    IsCompactOperator ((cornerStripDbar F.corner δ 4).comp (F.intoModel.sourceMap δ 4) -
      (F.intoModel.targetMap 4).comp (blockStripJetOperator δ P 4 M)) := by
  obtain ⟨C, hC, κ, hκ, hdecay⟩ := F.intoDecay
  simpa only [ENNReal.coe_ofNat, cornerStripDbar, BlockStripFibreMap.sourceMap,
    BlockStripFibreMap.targetMap] using
    isCompactOperator_blockStripJetOperator_fibreField_defect_of_exp_decay
    δ hδ P (Pcorner F.corner) (p := (4 : ℝ≥0)) (by norm_num)
    F.intoModel.toFun F.intoModel.smooth F.intoModel.jetBound F.intoModel.valueBound F.intoModel.mapsPlanes
    J (cornerPrincipalField F.corner) S 0 M (cornerDbarField F.corner)
    hM (cornerDbarField_formula F.corner) F.intoPrincipal F.intoBound hC hκ hdecay

private theorem compact_outOfModel (F : BlockStripCornerPatch (t := t) P J S)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1) :
    IsCompactOperator ((blockStripJetOperator δ P 4 M).comp (F.outOfModel.sourceMap δ 4) -
      (F.outOfModel.targetMap 4).comp (cornerStripDbar F.corner δ 4)) := by
  obtain ⟨C, hC, κ, hκ, hdecay⟩ := F.outDecay
  simpa only [ENNReal.coe_ofNat, cornerStripDbar, BlockStripFibreMap.sourceMap,
    BlockStripFibreMap.targetMap] using
    isCompactOperator_blockStripJetOperator_fibreField_defect_of_exp_decay
    δ hδ (Pcorner F.corner) P (p := (4 : ℝ≥0)) (by norm_num)
    F.outOfModel.toFun F.outOfModel.smooth F.outOfModel.jetBound F.outOfModel.valueBound F.outOfModel.mapsPlanes
    (cornerPrincipalField F.corner) J 0 S (cornerDbarField F.corner) M
    (cornerDbarField_formula F.corner) hM F.outPrincipal F.outBound hC hκ hdecay

end BlockStripCornerPatch

/-- Localize the inverse of each actual weighted corner and sum the resulting maps.
The pointwise partition identity yields a two-sided compact parametrix on the
literal moving-plane source and target. -/
theorem exists_blockStripJetOperator_parametrix_of_cornerPatches
    {t : ℝ} {ι : Type} [Fintype ι] (δ : ℝ) (hδ : 0 ≤ δ)
    (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (F : ι → BlockStripCornerPatch (t := t) P J S)
    (hInv : ∀ c : Corner t, (cornerStripDbar c δ 4).IsInvertible)
    (hpartition : ∀ᵐ z ∂μStrip, ∀ v : V,
      ∑ i, (F i).outOfModel.toFun z ((F i).intoModel.toFun z v) = v) :
    ∃ Q : StripLp (E := V) 4 →L[ℝ] StripW1p δ P 4,
      IsCompactOperator (Q.comp (blockStripJetOperator δ P 4 M) -
        ContinuousLinearMap.id ℝ (StripW1p δ P 4)) ∧
      IsCompactOperator ((blockStripJetOperator δ P 4 M).comp Q -
        ContinuousLinearMap.id ℝ (StripLp (E := V) 4)) ∧
      (blockStripJetOperator δ P 4 M).IsFredholm := by
  classical
  choose e he using fun i ↦ hInv (F i).corner
  let A := fun i ↦ (F i).intoModel
  let B := fun i ↦ (F i).outOfModel
  have hsource := stripFibrePartition_source A B 4 δ hδ hpartition
  have htarget := stripFibrePartition_target A B 4 hpartition
  have hInto (i : ι) := (F i).compact_intoModel δ hδ M hM
  have hOut (i : ι) := (F i).compact_outOfModel δ hδ M hM
  have hLeft (i : ι) : IsCompactOperator
      ((e i).toContinuousLinearMap.comp ((A i).sourceMap δ 4) -
        ((A i).targetMap 4).comp (blockStripJetOperator δ P 4 M)) := by
    rw [he i]
    exact hInto i
  have hRight (i : ι) : IsCompactOperator
      ((blockStripJetOperator δ P 4 M).comp ((B i).sourceMap δ 4) -
        ((B i).targetMap 4).comp (e i).toContinuousLinearMap) := by
    rw [he i]
    exact hOut i
  obtain ⟨hL, hR⟩ := finiteStripParametrix_compact_defects (blockStripJetOperator δ P 4 M)
    e (fun i ↦ (A i).sourceMap δ 4) (fun i ↦ (B i).sourceMap δ 4)
      (fun i ↦ (A i).targetMap 4) (fun i ↦ (B i).targetMap 4) hsource htarget hLeft hRight
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  refine ⟨_, hL, hR, ?_⟩
  exact ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hL hR

/-- The actual corner estimates supply every local inverse at one common interval
of weights. The native moving-plane operator is Fredholm throughout that interval
when its localized frames form the indicated pointwise partition. -/
theorem exists_smallWeight_isFredholm_blockStripJetOperator_of_cornerPatches
    {t : ℝ} {ι : Type} [Fintype ι] (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (F : ι → BlockStripCornerPatch (t := t) P J S)
    (hpartition : ∀ᵐ z ∂μStrip, ∀ v : V,
      ∑ i, (F i).outOfModel.toFun z ((F i).intoModel.toFun z v) = v) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε → (blockStripJetOperator δ P 4 M).IsFredholm := by
  obtain ⟨ε, hε, hInv⟩ := exists_uniform_smallWeight_cornerStripDbarFour_isInvertible ht0 ht
  refine ⟨ε, hε, fun δ hδ hlt ↦ ?_⟩
  have hinv (c : Corner t) : (cornerStripDbar c δ 4).IsInvertible :=
    hInv c δ (by simpa only [abs_of_nonneg hδ] using hlt)
  obtain ⟨_, _, _, hFred⟩ := exists_blockStripJetOperator_parametrix_of_cornerPatches
    δ hδ P J S M hM F hinv hpartition
  exact hFred

end JainFirst.Native.Slice.Block
