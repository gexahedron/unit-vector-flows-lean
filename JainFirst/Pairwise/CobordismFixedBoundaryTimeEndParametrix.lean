module

public import JainFirst.Native.StripAnalysis.TransverseModel
public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.StripAnalysis.TransverseModel
import JainFirst.Native.StripAnalysis.FibreDefect

/-!
# The native two-sided parametrix allows nonautonomous end models

Interior patches may use the existing constant transverse models.
A tail instead has a literal bounded variable principal and potential,
with an actual model inverse at the same disputed weight. Exact
intertwining is required only where its localized fibre maps are
nonzero. The lower-order defects, and only those, are compact.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Pairwise

open NativeInterface.V2
open Native.StripAnalysis
open Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A localized actual operator patch with an explicitly specified,
possibly nonautonomous, full-strip model. -/
structure CobordismFixedBoundaryTimeEndPatch (P : Planes) (J S : Point → Endo) where
  modelPlanes : Planes
  modelPrincipal : Point → Endo
  modelPotential : Point → Endo
  modelSymbol : Lp (Jet →L[ℝ] V) ∞ ν
  modelExact : ∀ᵐ z ∂ν, ∀ q : Jet,
    modelSymbol z q = q.2.1 + modelPrincipal z q.2.2 + modelPotential z q.1
  intoModel : StripFibreMap P modelPlanes
  outOfModel : StripFibreMap modelPlanes P
  intoPrincipal : ∀ᵐ z ∂ν, ∀ v, modelPrincipal z (intoModel.toFun z v) = intoModel.toFun z (J z v)
  outPrincipal : ∀ᵐ z ∂ν, ∀ v, J z (outOfModel.toFun z v) = outOfModel.toFun z (modelPrincipal z v)
  intoBound : MemLp (stripFibreCRCorrection intoModel.toFun modelPrincipal S modelPotential) ∞ ν
  outBound : MemLp (stripFibreCRCorrection outOfModel.toFun J modelPotential S) ∞ ν
  intoDecay : ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂ν,
    ‖stripFibreCRCorrection intoModel.toFun modelPrincipal S modelPotential z‖ ≤ C * Real.exp (-κ * |z.1|)
  outDecay : ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂ν,
    ‖stripFibreCRCorrection outOfModel.toFun J modelPotential S z‖ ≤ C * Real.exp (-κ * |z.1|)

variable [FiniteDimensional ℝ V]

/-- The existing compact-core constant transverse patches are a special case
of the exact native model used here. -/
def CobordismFixedBoundaryTimeEndPatch.ofConstant
    {P : Planes} {J S : Point → Endo} (F : StripTransverseModelPatch P J S) :
    CobordismFixedBoundaryTimeEndPatch P J S where
  modelPlanes := F.model.planes
  modelPrincipal := F.model.principal
  modelPotential := 0
  modelSymbol := constantStripJetSymbol (F.model.principal 0)
  modelExact := (constantStripJetSymbol_ae (F.model.principal 0)).mono (fun z hz q ↦ by
    rw [hz]
    simp [StripTransverseModel.principal])
  intoModel := F.intoModel
  outOfModel := F.outOfModel
  intoPrincipal := F.intoPrincipal
  outPrincipal := F.outPrincipal
  intoBound := F.intoBound
  outBound := F.outBound
  intoDecay := F.intoDecay
  outDecay := F.outDecay


/-- The constant-core adapter reads the exact original weighted model. -/
theorem CobordismFixedBoundaryTimeEndPatch.ofConstant_operator
    {P : Planes} {J S : Point → Endo} (F : StripTransverseModelPatch P J S) (δ : ℝ) :
    stripJetOperator δ (ofConstant F).modelPlanes 4 (ofConstant F).modelSymbol =
      stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4 :=
  stripJetOperator_constantStripJetSymbol 4 δ
    (fun b ↦ if b = true then F.model.upperPlane else F.model.lowerPlane) (F.model.principal 0)

/-- An explicitly realized family of actual constant-core and genuinely
nonautonomous tail patches gives a two-sided compact parametrix on the
same weighted native strip. This theorem does not impose constancy on
any tail reference. -/
theorem exists_cobordismFixedBoundary_timeEnd_compactParametrix
    {ι : Type} [Fintype ι] (δ : ℝ) (hδ : 0 ≤ δ)
    (P : Planes) (J S : Point → Endo) (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (F : ι → CobordismFixedBoundaryTimeEndPatch P J S)
    (hInv : ∀ i, (stripJetOperator δ (F i).modelPlanes 4 (F i).modelSymbol).IsInvertible)
    (hPartition : ∀ᵐ z ∂ν, ∀ v : V,
      ∑ i, (F i).outOfModel.toFun z ((F i).intoModel.toFun z v) = v) :
    ∃ Q : StripLp (E := V) 4 →L[ℝ] StripW1p δ P 4,
      IsCompactOperator (Q.comp (stripJetOperator δ P 4 M) - ContinuousLinearMap.id ℝ (StripW1p δ P 4)) ∧
      IsCompactOperator ((stripJetOperator δ P 4 M).comp Q - ContinuousLinearMap.id ℝ (StripLp (E := V) 4)) ∧
      (stripJetOperator δ P 4 M).IsFredholm := by
  classical
  choose e he using hInv
  let A (i : ι) := (F i).intoModel
  let B (i : ι) := (F i).outOfModel
  let D := stripJetOperator δ P 4 M
  have hSource := stripFibrePartition_source A B 4 δ hδ hPartition
  have hTarget := stripFibrePartition_target A B 4 hPartition
  have hLeft (i : ι) : IsCompactOperator ((e i).toContinuousLinearMap.comp ((A i).sourceMap δ 4) -
      ((A i).targetMap 4).comp D) := by
    rw [he i]
    obtain ⟨C, hC, κ, hκ, hRate⟩ := (F i).intoDecay
    simpa only [ENNReal.coe_ofNat, StripFibreMap.sourceMap, StripFibreMap.targetMap] using
      isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay δ hδ P (F i).modelPlanes
        (p := (4 : ℝ≥0)) (by norm_num) (A i).toFun (A i).smooth (A i).jetBound (A i).valueBound
        (A i).mapsPlanes J (F i).modelPrincipal S (F i).modelPotential M (F i).modelSymbol
        hM (F i).modelExact (F i).intoPrincipal (F i).intoBound hC hκ hRate
  have hRight (i : ι) : IsCompactOperator (D.comp ((B i).sourceMap δ 4) -
      ((B i).targetMap 4).comp (e i).toContinuousLinearMap) := by
    rw [he i]
    obtain ⟨C, hC, κ, hκ, hRate⟩ := (F i).outDecay
    simpa only [ENNReal.coe_ofNat, StripFibreMap.sourceMap, StripFibreMap.targetMap] using
      isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay δ hδ (F i).modelPlanes P
        (p := (4 : ℝ≥0)) (by norm_num) (B i).toFun (B i).smooth (B i).jetBound (B i).valueBound
        (B i).mapsPlanes (F i).modelPrincipal J (F i).modelPotential S (F i).modelSymbol M
        (F i).modelExact hM (F i).outPrincipal (F i).outBound hC hκ hRate
  obtain ⟨hL, hR⟩ := finiteStripParametrix_compact_defects D e
    (fun i ↦ (A i).sourceMap δ 4) (fun i ↦ (B i).sourceMap δ 4)
    (fun i ↦ (A i).targetMap 4) (fun i ↦ (B i).targetMap 4) hSource hTarget hLeft hRight
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  exact ⟨_, hL, hR, ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hL hR⟩

end JainFirst.Pairwise
