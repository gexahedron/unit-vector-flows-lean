module

public import JainFirst.Unconditional.DiscRightInverse.Abstract
public import JainFirst.Floer.GraphDiscNativeMarkedSection
public import JainFirst.Floer.GraphDiscNativeEvaluation
public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.DiscPotential

/-!
# One packaged disc chart of an evaluation-fibre element (lane `disc_right_inverse`, part D2)

The published intrinsic endpoint sections of the graph fibres
(`exists_graphVertexNativeFibreEndpointSection_intrinsic`,
`exists_graphStageNativeFibreEndpointSection_intrinsic`) exist only under `∃`. The structure
`DiscFaceChart brane J a q` keeps ONE choice of all their witnesses for the fibre element `a`:

* `disc`: the representative, marked at `1`, of the quotient point of `a` (`quotient`, `mark`);
* `planes`, `marked`: the retained physical marked section `GraphDiscNativeMarkedSection` with the
  full derivative `marked.linearization` of index `dim L + 2`, its source normalization and the
  original marked conformal quotient chart;
* `evaluation`: the intrinsic marked evaluation `GraphDiscNativeEvaluation` in the brane chart,
  on the slice kernel, with its derivative onto on the kernel of the sliced operator;
* `geometry`: the three physical endpoint clauses `GraphDiscEndpointGeometry`.

From these fields: the disc operator `operator` (the full derivative restricted to the slice
kernel, i.e. the operator `A` of `DiscEndpointChart`) is Fredholm of index `dim L` and onto, it is
the derivative of the actual nonlinear residual on the slice; the disc evaluation
`discEvaluation` (`= fderiv ℝ evaluation.evaluation 0`) is onto on the kernel of `operator`; the
base point `evaluation.centre` lies over the fibre point `p₀`.

`DiscFaceInverse brane J a q` adds, on the SAME chart, a bounded right inverse `Q` of `operator`
and a bounded lift `K` of `discEvaluation` into the kernel of `operator`
(`DiscFaceChart.exists_inverse`: every chart carries such data).
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance discChartSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc

/-- ONE choice of the witnesses of the published intrinsic endpoint section of the fibre element
`a`, read in the brane `brane`, at the exponent `q`. -/
structure DiscFaceChart (brane : BraneData I M) (J : SmoothAlmostComplexStructure I M)
    {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} (a : MaslovTwoEvaluationFiber J μL p₀)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] where
  /-- The representative of the quotient point of `a`. -/
  disc : MarkedDisc (L := L) J 1 a.1.val
  quotient : (Quotient.mk _ disc : DiscModuli J 1 a.1.val) = a.2.val
  mark : disc.mark 0 = ⟨1, by simp [discBoundary]⟩
  /-- The boundary planes of the completed source. -/
  planes : ℂ → Submodule ℝ E
  /-- The retained physical marked section of full index `dim L + 2`. -/
  marked : GraphDiscNativeMarkedSection (p := q) planes J disc
    ((Module.finrank ℝ brane.modelSpace : ℤ) + 2)
  /-- The intrinsic marked evaluation in the brane chart, on the slice kernel. -/
  evaluation : GraphDiscNativeEvaluation (X := marked.normalization.slice.ker)
    brane.model brane.embedding (Subtype.val ⁻¹' marked.U) (fun x z ↦ marked.map x.val z)
    (marked.linearization.comp marked.normalization.slice.ker.subtypeL)
  /-- The physical endpoint clauses of the same section. -/
  geometry : GraphDiscEndpointGeometry brane marked.toGraphDiscSection

namespace DiscFaceChart

variable {brane : BraneData I M} {J : SmoothAlmostComplexStructure I M}
  {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} {a : MaslovTwoEvaluationFiber J μL p₀}
  {q : ℝ≥0∞} [Fact (1 ≤ q)] (c : DiscFaceChart brane J a q)

/-- The source of the disc operator: the kernel of the retained slice (the marked slice). -/
abbrev source : Submodule ℝ (RealCompactDiscW1p (p := q) c.planes) :=
  c.marked.normalization.slice.ker

/-- **The disc operator** `D_disc`: the full derivative restricted to the marked slice. -/
def operator : c.source →L[ℝ] Lp E q μD :=
  c.marked.linearization.comp c.marked.normalization.slice.ker.subtypeL

/-- **The disc evaluation** `ev_disc`: the derivative at `0` of the intrinsic evaluation at the
mark `1`, with values in the model space of the brane. -/
def discEvaluation : c.source →L[ℝ] brane.modelSpace :=
  c.evaluation.derivative

theorem operator_apply (x : c.source) : c.operator x = c.marked.linearization x.val := rfl

/-- The disc operator is Fredholm. -/
theorem operator_isFredholm :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := c.source) (F := Lp E q μD) c.operator :=
  (c.marked.toGraphDiscSlicedRegularSection.sliced_regular).1

/-- The disc operator has index `dim L`. -/
theorem operator_index :
    ContinuousLinearMap.index (𝕜 := ℝ) (E := c.source) (F := Lp E q μD) c.operator =
      (Module.finrank ℝ brane.modelSpace : ℤ) := by
  have h := (c.marked.toGraphDiscSlicedRegularSection.sliced_regular).2.1
  change ContinuousLinearMap.index (𝕜 := ℝ) (E := c.source) (F := Lp E q μD) c.operator =
    ((Module.finrank ℝ brane.modelSpace : ℤ) + 2) - 2 at h
  rw [h]
  ring

/-- The disc operator is onto. -/
theorem operator_surjective : Surjective c.operator :=
  (c.marked.toGraphDiscSlicedRegularSection.sliced_regular).2.2

/-- The disc operator is the derivative at `0` of the actual nonlinear residual on the slice. -/
theorem operator_hasFDerivAt :
    HasFDerivAt (fun x : c.source ↦ c.marked.residual x.val) c.operator 0 :=
  c.marked.toGraphDiscSlicedRegularSection.sliced_residual_hasFDerivAt

/-- The disc evaluation is the Fréchet derivative of the literal intrinsic evaluation. -/
theorem discEvaluation_eq_fderiv : c.discEvaluation = fderiv ℝ c.evaluation.evaluation 0 :=
  c.evaluation.derivative_eq_fderiv

theorem discEvaluation_hasFDerivAt : HasFDerivAt c.evaluation.evaluation c.discEvaluation 0 :=
  c.evaluation.hasFDerivAt_zero

/-- The disc evaluation is onto on the kernel of the disc operator. -/
theorem discEvaluation_kernel_onto :
    ∀ v : brane.modelSpace, ∃ x : c.source, c.operator x = 0 ∧ c.discEvaluation x = v :=
  c.evaluation.kernel_onto

theorem discEvaluation_surjective_ker :
    Surjective (c.discEvaluation.domRestrict c.operator.ker) :=
  surjective_domRestrict_ker_of_kernel_onto c.operator c.discEvaluation
    c.discEvaluation_kernel_onto

/-- The centre of the retained section is the representative. -/
theorem map_zero : c.marked.map 0 = c.disc.map.val.toFun := c.marked.map_zero

/-- The representative takes the fibre point at the mark `1`. -/
theorem disc_value_mark : c.disc.map.val.toFun 1 = p₀.val := by
  have h : DiscModuli.eval 0 (Quotient.mk _ c.disc : DiscModuli J 1 a.1.val) = p₀ :=
    c.quotient ▸ a.2.property
  have hv := congrArg Subtype.val h
  change c.disc.map.val.toFun (c.disc.mark 0).val = p₀.val at hv
  simpa only [c.mark] using hv

/-- The base point of the brane chart of the evaluation lies over the fibre point. -/
theorem centre_embedding : brane.embedding c.evaluation.centre = p₀.val := by
  have h := c.evaluation.centre_map
  change brane.embedding c.evaluation.centre = c.marked.map 0 1 at h
  rw [h, c.map_zero, c.disc_value_mark]

end DiscFaceChart

/-- A packaged disc chart together with a bounded right inverse of its disc operator and a
bounded lift of its disc evaluation into the kernel of that operator, all on the same chart. -/
structure DiscFaceInverse (brane : BraneData I M) (J : SmoothAlmostComplexStructure I M)
    {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} (a : MaslovTwoEvaluationFiber J μL p₀)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] where
  /-- The chosen chart. -/
  chart : DiscFaceChart brane J a q
  /-- `Q_disc`. -/
  rightInverse : Lp E q μD →L[ℝ] chart.source
  rightInverse_spec : chart.operator.comp rightInverse = ContinuousLinearMap.id ℝ (Lp E q μD)
  /-- `K`. -/
  lift : brane.modelSpace →L[ℝ] chart.operator.ker
  lift_spec : (chart.discEvaluation.domRestrict chart.operator.ker).comp lift =
    ContinuousLinearMap.id ℝ brane.modelSpace

/-- Every packaged chart carries a right inverse and a lift (on the same chart). -/
theorem DiscFaceChart.exists_inverse {brane : BraneData I M}
    {J : SmoothAlmostComplexStructure I M} {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L}
    {a : MaslovTwoEvaluationFiber J μL p₀} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : DiscFaceChart brane J a q) :
    ∃ d : DiscFaceInverse brane J a q, d.chart = c := by
  obtain ⟨Q, hQ⟩ := exists_rightInverse_of_surjective_isFredholm c.operator
    c.operator_isFredholm c.operator_surjective
  obtain ⟨K, hK⟩ := exists_kernel_lift c.operator c.discEvaluation c.discEvaluation_kernel_onto
  exact ⟨⟨c, Q, hQ, K, hK⟩, rfl⟩

end JainFirst.Unconditional.DiscRightInverse
