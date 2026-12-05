module

public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationCoverage
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationCoverage
public import JainFirst.Floer.GraphDiscMarkedIntrinsic
import all JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationCoverage
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationCoverage
import all JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Original graph-disc evaluation in the original intrinsic brane models

Every original native Maslov-two fibre point retains its full integral
class and quotient point.  The selected section charts that same marked
quotient and has actual sliced Fredholm index dim(L); its literal brane
evaluation has surjective derivative on that identical sliced CR kernel.
These are coupled constructions, not properties of an independently
chosen older section.
-/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local instance graphDiscNativeEvaluationIntrinsicSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

/-- On the retained nonlinear zero chart, the same intrinsic lift is
the actual original quotient evaluation, with its literal extended-chart
equation.  No differentiability of the topological quotient chart is used. -/
theorem GraphDiscNativeMarkedSection.intrinsicEvaluation_zeroChart
    {E₀ H₀ M F H N : Type}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀}
    [MetricSpace M] [ChartedSpace H₀ M] [IsManifold I₀ ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I' : ModelWithCorners ℝ F H} {embed : N → M}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : ℂ → Submodule ℝ E₀}
    {J : SmoothAlmostComplexStructure I₀ M} {support : Set M} {B : DiscClass support}
    {u₀ : MarkedDisc (L := support) J 1 B} {k : ℤ}
    (d : GraphDiscNativeMarkedSection (p := p) P J u₀ k)
    (e : GraphDiscNativeEvaluation (X := d.normalization.slice.ker) I' embed (Subtype.val ⁻¹' d.U)
      (fun x z ↦ d.map x.val z) (d.linearization.comp d.normalization.slice.ker.subtypeL))
    (x : {x : d.normalization.slice.ker // d.residual x.val = 0})
    (hx : x ∈ d.zeroChart.source) (he : x.val ∈ e.region) :
    ∃ z : N, embed z = (DiscModuli.eval 0 (d.zeroChart x)).val ∧
      z ∈ (extChartAt I' e.centre).source ∧
      e.evaluation x.val = extChartAt I' e.centre z - extChartAt I' e.centre e.centre := by
  obtain ⟨u, hm, hp, hq⟩ := d.zeroChart_physical x hx
  obtain ⟨z, hz, hs, hv⟩ := e.lift x.val he
  have hphysical : (DiscModuli.eval 0 (d.zeroChart x)).val = d.map x.val.val 1 := by
    rw [hq]
    change u.map.val.toFun (u.mark 0).val = d.map x.val.val 1
    rw [hm]
    exact hp (by simp [closedDisc])
  exact ⟨z, hz.trans hphysical.symm, hs, hv⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Every original vertex-brane fibre has one evaluated marked section
in the original brane model, with full index dim(L)+2. -/
theorem exists_graphVertexNativeFibreEvaluatedSection_intrinsic (hq : 2 < q)
    (p₀ : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ d : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u
          ((Module.finrank ℝ (graphBranes G φ Floer.V2.Label.vertex).modelSpace : ℤ) + 2),
          Nonempty (GraphDiscNativeEvaluation (X := d.normalization.slice.ker)
            (graphBranes G φ Floer.V2.Label.vertex).model
            (graphBranes G φ Floer.V2.Label.vertex).embedding
            (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
            (d.linearization.comp d.normalization.slice.ker.subtypeL)) := by
  rw [graphDiscVertexBrane_dimension, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨u, hu, hm, planes, d, hd⟩ :=
    exists_graphVertexNativeFibreIntrinsicSection G φ hq p₀ a
  refine ⟨u, hu, hm, planes, d, ?_⟩
  simpa only [graphBranes] using hd

omit [DecidableEq V] in
/-- Every original mixed-stage fibre has one evaluated marked section
in the original stage model, including all constant antidiagonal and
circle factors and either original hemisphere. -/
theorem exists_graphStageNativeFibreEvaluatedSection_intrinsic (hq : 2 < q)
    (s : Finset E) (p₀ : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ d : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u
          ((Module.finrank ℝ (nativeStageBrane s).modelSpace : ℤ) + 2),
          Nonempty (GraphDiscNativeEvaluation (X := d.normalization.slice.ker) (nativeStageBrane s).model
            (nativeStageBrane s).embedding (Subtype.val ⁻¹' d.U)
            (fun x z ↦ d.map x.val z)
            (d.linearization.comp d.normalization.slice.ker.subtypeL)) := by
  rw [graphDiscStageBrane_dimension, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨u, hu, hm, planes, d, hd⟩ :=
    exists_graphStageNativeFibreIntrinsicSection G φ hq s p₀ a
  refine ⟨u, hu, hm, planes, d, ?_⟩
  simpa only [nativeStageBrane] using hd

end JainFirst.NativeInterface.V2
