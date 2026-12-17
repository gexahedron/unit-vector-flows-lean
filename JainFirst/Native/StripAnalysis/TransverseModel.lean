module

public import JainFirst.Native.BlockF2CompatibleStripInverse
public import JainFirst.Native.BlockF2FiniteParametrix
public import JainFirst.Native.StripAnalysis.FibrePartition
public import JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2FibreTransport


/-!
# Arbitrary compatible transverse models for the literal native strip

Each localized inverse uses its own constant compatible structure and two
transverse Lagrangian planes. This preserves the actual plane geometry of
individual ends in the common parametrix construction.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae stripPrincipalJet
  exists_smallWeight_stripConstantPrincipal_isInvertible finiteStripParametrix_compact_defects)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The actual constant coefficient and compatible transverse planes used on
one end or on a compact-core patch. -/
structure StripTransverseModel (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  form : SymplecticForm V
  complexStructure : AlmostComplexStructure V
  lowerPlane : Submodule ℝ V
  upperPlane : Submodule ℝ V
  compatible : form.Compatible complexStructure
  lowerLagrangian : form.IsLagrangian lowerPlane
  upperLagrangian : form.IsLagrangian upperPlane
  transverse : Disjoint lowerPlane upperPlane

variable [FiniteDimensional ℝ V]

namespace StripTransverseModel

@[expose] def planes (c : StripTransverseModel V) : PlaneField :=
  fun side _ ↦ if side = true then c.upperPlane else c.lowerPlane

@[expose] def principal (c : StripTransverseModel V) (_ : Point) : Endomorphism :=
  c.complexStructure.toLinearMap.toContinuousLinearMap

omit [FiniteDimensional ℝ V] in
@[simp] theorem planes_false (c : StripTransverseModel V) (s : ℝ) : c.planes false s = c.lowerPlane := rfl

omit [FiniteDimensional ℝ V] in
@[simp] theorem planes_true (c : StripTransverseModel V) (s : ℝ) : c.planes true s = c.upperPlane := rfl

private def symbol (c : StripTransverseModel V) : Lp Symbol ∞ μStrip :=
  (memLp_top_const (stripPrincipalJet (c.principal 0))).toLp (fun _ ↦ stripPrincipalJet (c.principal 0))

private theorem symbol_ae (c : StripTransverseModel V) :
    ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      c.symbol z q = q.2.1 + c.principal z q.2.2 + (0 : Point → Endomorphism) z q.1 := by
  filter_upwards [(memLp_top_const (μ := μStrip) (stripPrincipalJet (c.principal 0))).coeFn_toLp]
    with z hz
  intro q
  change c.symbol z = _ at hz
  rw [hz]
  change q.2.1 + c.principal 0 q.2.2 =
    q.2.1 + c.principal z q.2.2 + (0 : Point → Endomorphism) z q.1
  simp only [Pi.zero_apply, zero_apply, add_zero]
  rfl

private theorem operator_eq (c : StripTransverseModel V) (δ : ℝ) :
    stripJetOperator δ c.planes 4 c.symbol = stripConstantPrincipal (c.principal 0) δ c.planes 4 := by
  ext1 x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ c.planes 4 c.symbol x, c.symbol_ae,
    stripConstantPrincipal_ae (c.principal 0) δ c.planes 4 x] with z hz hsym hg
  change stripJetOperator δ c.planes 4 c.symbol x z = _ at hz
  change stripConstantPrincipal (c.principal 0) δ c.planes 4 x z = _ at hg
  rw [hz, hsym, hg]
  simp only [Pi.zero_apply, zero_apply, add_zero]
  rfl

/-- The checked constant representative is invertible in the literal norm at
all sufficiently small weights for this particular transverse geometry. -/
theorem exists_smallWeight_isInvertible (c : StripTransverseModel V) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible :=
  exists_smallWeight_stripConstantPrincipal_isInvertible
    c.compatible c.lowerLagrangian c.upperLagrangian c.transverse

end StripTransverseModel

/-- Localized frame maps into and out of a genuine transverse constant model. -/
structure StripTransverseModelPatch (P : PlaneField) (J S : Point → Endomorphism) where
  model : StripTransverseModel V
  intoModel : StripFibreMap P model.planes
  outOfModel : StripFibreMap model.planes P
  intoPrincipal : ∀ᵐ z ∂μStrip, ∀ v, model.principal z (intoModel.toFun z v) =
    intoModel.toFun z (J z v)
  outPrincipal : ∀ᵐ z ∂μStrip, ∀ v, J z (outOfModel.toFun z v) =
    outOfModel.toFun z (model.principal z v)
  intoBound : MemLp (stripFibreCRCorrection intoModel.toFun model.principal S 0) ∞ μStrip
  outBound : MemLp (stripFibreCRCorrection outOfModel.toFun J 0 S) ∞ μStrip
  intoDecay : ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂μStrip,
    ‖stripFibreCRCorrection intoModel.toFun model.principal S 0 z‖ ≤ C * Real.exp (-κ * |z.1|)
  outDecay : ∃ C ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ᵐ z ∂μStrip,
    ‖stripFibreCRCorrection outOfModel.toFun J 0 S z‖ ≤ C * Real.exp (-κ * |z.1|)

namespace StripTransverseModelPatch

variable {P : Bool → ℝ → Submodule ℝ V} {J S : Point → V →L[ℝ] V}

private theorem compact_intoModel (F : StripTransverseModelPatch P J S)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1) :
    IsCompactOperator ((stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4).comp
      (F.intoModel.sourceMap δ 4) -
        (F.intoModel.targetMap 4).comp (stripJetOperator δ P 4 M)) := by
  obtain ⟨C, hC, κ, hκ, hdecay⟩ := F.intoDecay
  rw [← F.model.operator_eq]
  simpa only [ENNReal.coe_ofNat, StripFibreMap.sourceMap, StripFibreMap.targetMap] using
    isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay δ hδ P F.model.planes
      (p := (4 : ℝ≥0)) (by norm_num)
      F.intoModel.toFun F.intoModel.smooth F.intoModel.jetBound F.intoModel.valueBound
      F.intoModel.mapsPlanes J F.model.principal S 0 M F.model.symbol hM F.model.symbol_ae
      F.intoPrincipal F.intoBound hC hκ hdecay

private theorem compact_outOfModel (F : StripTransverseModelPatch P J S)
    (δ : ℝ) (hδ : 0 ≤ δ) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1) :
    IsCompactOperator ((stripJetOperator δ P 4 M).comp (F.outOfModel.sourceMap δ 4) -
      (F.outOfModel.targetMap 4).comp
        (stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4)) := by
  obtain ⟨C, hC, κ, hκ, hdecay⟩ := F.outDecay
  rw [← F.model.operator_eq]
  simpa only [ENNReal.coe_ofNat, StripFibreMap.sourceMap, StripFibreMap.targetMap] using
    isCompactOperator_stripJetOperator_fibreField_defect_of_exp_decay δ hδ F.model.planes P
      (p := (4 : ℝ≥0)) (by norm_num)
      F.outOfModel.toFun F.outOfModel.smooth F.outOfModel.jetBound F.outOfModel.valueBound
      F.outOfModel.mapsPlanes F.model.principal J 0 S F.model.symbol M F.model.symbol_ae hM
      F.outPrincipal F.outBound hC hκ hdecay

end StripTransverseModelPatch

/-- At a prescribed nonnegative weight, the local model inverses give a
two-sided compact parametrix and Fredholmness on the literal native strip. -/
theorem exists_stripJetOperator_parametrix_of_transverseModelPatches
    {ι : Type} [Fintype ι] (δ : ℝ) (hδ : 0 ≤ δ)
    (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (F : ι → StripTransverseModelPatch P J S)
    (hinv : ∀ i : ι,
      (stripConstantPrincipal ((F i).model.principal 0) δ (F i).model.planes 4).IsInvertible)
    (hpartition : ∀ᵐ z ∂μStrip, ∀ v : V,
      ∑ i, (F i).outOfModel.toFun z ((F i).intoModel.toFun z v) = v) :
    ∃ Q : StripLp (E := V) 4 →L[ℝ] StripW1p δ P 4,
      IsCompactOperator (Q.comp (stripJetOperator δ P 4 M) -
        ContinuousLinearMap.id ℝ (StripW1p δ P 4)) ∧
      IsCompactOperator ((stripJetOperator δ P 4 M).comp Q -
        ContinuousLinearMap.id ℝ (StripLp (E := V) 4)) ∧
      (stripJetOperator δ P 4 M).IsFredholm := by
  classical
  choose e he using hinv
  let A := fun i ↦ (F i).intoModel
  let B := fun i ↦ (F i).outOfModel
  have hsource := stripFibrePartition_source A B 4 δ hδ hpartition
  have htarget := stripFibrePartition_target A B 4 hpartition
  have hLeft (i : ι) : IsCompactOperator
      ((e i).toContinuousLinearMap.comp ((A i).sourceMap δ 4) -
        ((A i).targetMap 4).comp (stripJetOperator δ P 4 M)) := by
    rw [he i]
    exact (F i).compact_intoModel δ hδ M hM
  have hRight (i : ι) : IsCompactOperator
      ((stripJetOperator δ P 4 M).comp ((B i).sourceMap δ 4) -
        ((B i).targetMap 4).comp (e i).toContinuousLinearMap) := by
    rw [he i]
    exact (F i).compact_outOfModel δ hδ M hM
  obtain ⟨hL, hR⟩ := finiteStripParametrix_compact_defects (stripJetOperator δ P 4 M)
    e (fun i ↦ (A i).sourceMap δ 4) (fun i ↦ (B i).sourceMap δ 4)
      (fun i ↦ (A i).targetMap 4) (fun i ↦ (B i).targetMap 4) hsource htarget hLeft hRight
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  exact ⟨_, hL, hR, ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one hL hR⟩

/-- A finite family of genuine transverse models has a common positive
interval on which every actual weighted model is invertible. -/
theorem StripTransverseModel.exists_uniform_smallWeight_isInvertible
    {ι : Type} [Fintype ι] (model : ι → StripTransverseModel V) :
    ∃ ε > (0 : ℝ), ∀ i : ι, ∀ δ : ℝ, |δ| < ε →
      (stripConstantPrincipal ((model i).principal 0) δ (model i).planes 4).IsInvertible := by
  classical
  choose ε hε hInv using fun i ↦ (model i).exists_smallWeight_isInvertible
  let η := Finset.univ.inf' (show (Finset.univ : Finset (Option ι)).Nonempty from
    ⟨none, Finset.mem_univ _⟩) (fun i ↦ i.elim (1 : ℝ) ε)
  have hη : 0 < η := by
    unfold η
    rw [Finset.lt_inf'_iff]
    intro i _
    cases i with
    | none => norm_num
    | some i => exact hε i
  have hηε (i : ι) : η ≤ ε i :=
    Finset.inf'_le (fun i : Option ι ↦ i.elim (1 : ℝ) ε) (Finset.mem_univ (some i))
  exact ⟨η, hη, fun i δ hδ ↦ hInv i δ (hδ.trans_le (hηε i))⟩

/-- Localize and sum the actual invertible models, selecting one common
interval of weights from their genuine transverse Lagrangian data. -/
theorem exists_smallWeight_isFredholm_stripJetOperator_of_transverseModelPatches
    {ι : Type} [Fintype ι] (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (F : ι → StripTransverseModelPatch P J S)
    (hpartition : ∀ᵐ z ∂μStrip, ∀ v : V,
      ∑ i, (F i).outOfModel.toFun z ((F i).intoModel.toFun z v) = v) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε → (stripJetOperator δ P 4 M).IsFredholm := by
  obtain ⟨ε, hε, hInv⟩ := StripTransverseModel.exists_uniform_smallWeight_isInvertible (fun i ↦ (F i).model)
  refine ⟨ε, hε, fun δ hδ hlt ↦ ?_⟩
  have hinv (i : ι) :
      (stripConstantPrincipal ((F i).model.principal 0) δ (F i).model.planes 4).IsInvertible :=
    hInv i δ (by rwa [abs_of_nonneg hδ])
  obtain ⟨_, _, _, hFredholm⟩ := exists_stripJetOperator_parametrix_of_transverseModelPatches
    δ hδ P J S M hM F hinv hpartition
  exact hFredholm

end JainFirst.Native.StripAnalysis
