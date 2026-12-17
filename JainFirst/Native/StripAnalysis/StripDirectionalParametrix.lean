module

public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
public import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.StripAnalysis.TransverseModel
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.StripAnalysis.CoreEnds
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm

/-! A common constant scalar zeroth-order term commutes with every
localized fibre map. The two actual compact parametrix errors are
unchanged at a fixed signed spectral weight. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Jet" => (V × V × V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [FiniteDimensional ℝ V] in
theorem stripJetOperator_directional_eq_sub (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Lp Symbol ∞ ν) (δ a : ℝ) :
    stripJetOperator δ P p (stripDirectionalSymbol M a) =
      stripJetOperator δ P p M - a • stripGrowingValueL δ P p := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  simp only [sub_apply,smul_apply]
  filter_upwards [stripJetOperator_ae δ P p (stripDirectionalSymbol M a) x,
    stripDirectionalSymbol_ae M a,stripJetOperator_ae δ P p M x,stripGrowingValueL_ae δ P p x,
    Lp.coeFn_sub (stripJetOperator δ P p M x) (a • stripGrowingValueL δ P p x),
    Lp.coeFn_smul a (stripGrowingValueL δ P p x)] with z hL hSym hR hx hSub hSmul
  rw [hL,hSym,hSub,Pi.sub_apply,hSmul,Pi.smul_apply,hR,hx]

omit [FiniteDimensional ℝ V] in
private theorem stripFibreMap_comp_growingValue {P Q : PlaneField} (F : StripFibreMap P Q)
    (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (stripGrowingValueL δ Q p).comp (F.sourceMap δ p) =
      (F.targetMap p).comp (stripGrowingValueL δ P p) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  exact (F.sourceMap_value_ae δ p x).trans (F.targetMap_ae p (stripGrowingValueL δ P p x)).symm

omit [FiniteDimensional ℝ V] in
private theorem directional_fibre_defect_eq {P Q : PlaneField} (F : StripFibreMap P Q)
    (M N : Lp Symbol ∞ ν) (δ a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (stripJetOperator δ Q p (stripDirectionalSymbol N a)).comp (F.sourceMap δ p) -
      (F.targetMap p).comp (stripJetOperator δ P p (stripDirectionalSymbol M a)) =
    (stripJetOperator δ Q p N).comp (F.sourceMap δ p) -
      (F.targetMap p).comp (stripJetOperator δ P p M) := by
  rw [stripJetOperator_directional_eq_sub,stripJetOperator_directional_eq_sub,
    ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul,stripFibreMap_comp_growingValue]
  abel

private theorem transverse_symbol_eq_constant (c : StripTransverseModel V) :
    c.symbol = constantStripJetSymbol (c.principal 0) := by
  apply Lp.ext
  filter_upwards [c.symbol_ae,constantStripJetSymbol_ae (c.principal 0)] with z hL hR
  apply ContinuousLinearMap.ext
  intro x
  rw [hL,hR]
  simp only [Pi.zero_apply,zero_apply,add_zero]
  rfl

private theorem transverse_directional_isInvertible (c : StripTransverseModel V) (a : ℝ)
    (hPos : (stripConstantPrincipal (c.principal 0) |a| c.planes 4).IsInvertible)
    (hNeg : (stripConstantPrincipal (c.principal 0) (-|a|) c.planes 4).IsInvertible) :
    (stripJetOperator 0 c.planes 4 (stripDirectionalSymbol c.symbol a)).IsInvertible := by
  rw [transverse_symbol_eq_constant]
  exact stationaryDirectionalStrip_isInvertible 4
    (fun side ↦ if side = true then c.upperPlane else c.lowerPlane) (c.principal 0) a (by norm_num) hPos hNeg

/-- Keep the original localized geometric maps. Shift the actual
operator and every invertible model by exactly the same constant. -/
theorem isFredholm_directional_of_transverseModelPatches
    {ι : Type} [Fintype ι] (a : ℝ)
    (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (F : ι → StripTransverseModelPatch P J S)
    (hPos : ∀ i, (stripConstantPrincipal ((F i).model.principal 0) |a| (F i).model.planes 4).IsInvertible)
    (hNeg : ∀ i, (stripConstantPrincipal ((F i).model.principal 0) (-|a|) (F i).model.planes 4).IsInvertible)
    (hPartition : ∀ᵐ z ∂ν, ∀ v : V, ∑ i, (F i).outOfModel.toFun z ((F i).intoModel.toFun z v) = v) :
    (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm := by
  classical
  choose e he using fun i ↦ transverse_directional_isInvertible (F i).model a (hPos i) (hNeg i)
  let D := stripJetOperator 0 P 4 (stripDirectionalSymbol M a)
  let A (i : ι) := (F i).intoModel
  let B (i : ι) := (F i).outOfModel
  have hSource := stripFibrePartition_source A B 4 0 le_rfl hPartition
  have hTarget := stripFibrePartition_target A B 4 hPartition
  have hL (i : ι) : IsCompactOperator ((e i).toContinuousLinearMap.comp ((A i).sourceMap 0 4) -
      ((A i).targetMap 4).comp D) := by
    change IsCompactOperator ((e i).toContinuousLinearMap.comp ((A i).sourceMap 0 4) -
      ((A i).targetMap 4).comp (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)))
    rw [he i,directional_fibre_defect_eq,(F i).model.operator_eq]
    exact (F i).compact_intoModel 0 le_rfl M hM
  have hR (i : ι) : IsCompactOperator (D.comp ((B i).sourceMap 0 4) -
      ((B i).targetMap 4).comp (e i).toContinuousLinearMap) := by
    change IsCompactOperator ((stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).comp
      ((B i).sourceMap 0 4) - ((B i).targetMap 4).comp (e i).toContinuousLinearMap)
    rw [he i,directional_fibre_defect_eq,(F i).model.operator_eq]
    exact (F i).compact_outOfModel 0 le_rfl M hM
  obtain ⟨h₀,h₁⟩ := finiteStripParametrix_compact_defects D e
    (fun i ↦ (A i).sourceMap 0 4) (fun i ↦ (B i).sourceMap 0 4)
    (fun i ↦ (A i).targetMap 4) (fun i ↦ (B i).targetMap 4) hSource hTarget hL hR
  let : CompleteSpace (StripW1p 0 P 4) := Submodule.topologicalClosure.completeSpace _
  exact ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one h₀ h₁

/-- Two genuine end comparisons and a finite core still give Fredholmness
of the actual directional derivative at the fixed spectral weight. -/
theorem isFredholm_stripJetOperator_directional_of_variablePrincipal
    (a : ℝ) (c : StripTransverseModel V)
    (actualForm : SymplecticForm V) (L : Submodule ℝ V) (hL : actualForm.IsLagrangian L)
    (P : PlaneField) (J : Point → AlmostComplexStructure V) (S : Point → Endomorphism)
    (hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip)
    (hc : ∀ z ∈ Floer.closedStrip, actualForm.Compatible (J z))
    (M : Lp Symbol ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + S z q.1)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ L)
    (hS : ContinuousOn S Floer.openStrip) {κ : ℝ} (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ*|z.1|))
    (R : ℝ) (hR : 0 ≤ R) (left right : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ)
    (hLeft : {z : Point | z.1 < -R} ⊆ left.region) (hRight : {z : Point | R < z.1} ⊆ right.region)
    (hInv : ∀ model ∈ ({c,left.model,right.model} : Set (StripTransverseModel V)),
      (stripConstantPrincipal (model.principal 0) |a| model.planes 4).IsInvertible ∧
      (stripConstantPrincipal (model.principal 0) (-|a|) model.planes 4).IsInvertible)
    (hBoundary : ∀ (side : Bool) (s : ℝ), |s| ≤ R+2 →
      ∃ (ι : Type) (_ : Fintype ι) (I : Set ℝ), IsOpen I ∧ s ∈ I ∧ ∃ q : ℝ → ι → V,
        (∀ i, ContDiffOn ℝ ∞ (fun t ↦ q t i) I) ∧
        (∀ t ∈ I, actualForm.IsLagrangian (P side t)) ∧
        (∀ t ∈ I, Submodule.span ℝ (range (q t)) = P side t)) :
    (stripJetOperator 0 P 4 (stripDirectionalSymbol M a)).IsFredholm := by
  let Frame := {F : StripTransverseLocalFrame P (stripAlmostComplexPrincipal J) κ //
    F.model ∈ ({c,left.model,right.model} : Set (StripTransverseModel V))}
  let fl : Frame := ⟨left,by simp⟩
  let fr : Frame := ⟨right,by simp⟩
  have hCore (z : Point) (hz : z ∈ stripCutoffCore R) : ∃ F : Frame, z ∈ F.val.region := by
    obtain ⟨F,hF,hzF⟩ := exists_variablePrincipal_coreFrames c actualForm L hL P J hJ hc
      R hκ.le hBoundary z hz
    exact ⟨⟨F,hF.symm ▸ (Set.mem_insert c {left.model,right.model})⟩,hzF⟩
  obtain ⟨ι,hi,G,φ,li,ri,R',hφ,hSupp,hCover,hTailL,hTailR⟩ :=
    exists_stripFrameCover_of_core_and_ends (fun F : Frame ↦ F.val)
      R hR fl fr hLeft hRight hCore
  let : Fintype ι := hi
  obtain ⟨Q,hModel,hPartition⟩ := exists_stripTransverseModelPatches_of_localFrames
    P (stripAlmostComplexPrincipal J) S (hJ.continuousOn.mono fun _ hz ↦ Ioo_subset_Icc_self hz)
    hS hJb κ hκ hSd (fun i ↦ (G i).val) φ hφ hSupp hCover li ri R' hTailL hTailR
  have he (i : ι) := hInv ((G i).val.model) (G i).property
  exact isFredholm_directional_of_transverseModelPatches a P (stripAlmostComplexPrincipal J) S M hM Q
    (fun i ↦ hModel i ▸ (he i).1) (fun i ↦ hModel i ▸ (he i).2) hPartition

end JainFirst.Native.StripAnalysis
