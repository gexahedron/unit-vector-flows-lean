module

public import JainFirst.Floer.GraphConstantDiscIntrinsicConstruction
public import JainFirst.Floer.GraphConstantDiscPhysicalGeometryRetained
public import JainFirst.Floer.GraphDiscNativeEvaluation
public import JainFirst.Floer.GraphRegroupingPhysicalClauses
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalGeometry
import all JainFirst.Floer.GraphConstantDiscIntrinsicCoordinates

/-!
# One constant factor with its physical geometry and intrinsic evaluation

The adapted coordinates, full derivative and original zero chart are
chosen once. An open restriction gives bounds for that same physical
frame. The restriction preserves its map, residual, derivative and
kernel evaluation literally; the native zero chart is restricted along
with it. No geometry certificate for a desired section is assumed.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Rewrite only the support-set index by its actual proved equality.
No geometric object or selected factor is replaced. -/
def GraphConstantDiscMarkedSection.regroupingSupportEq
    {P : Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
    {y : M} {S T : Set M} {k : ℤ} (h : S = T)
    (d : GraphConstantDiscMarkedSection (p := p) P J y S k) :
    GraphConstantDiscMarkedSection (p := p) P J y T k := by
  cases h
  exact d

theorem GraphConstantDiscMarkedSection.regroupingSupportEq_physical
    {P : Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
    {y : M} {S T : Set M} {k : ℤ} (h : S = T)
    (B : BraneData I M)
    (d : GraphConstantDiscMarkedSection (p := p) P J y S k)
    (hD : GraphRegroupingPhysicalClauses B d.toGraphDiscRegularSection.toGraphDiscSection) :
    GraphRegroupingPhysicalClauses B
      (d.regroupingSupportEq h).toGraphDiscRegularSection.toGraphDiscSection := by
  cases h
  exact hD

def GraphConstantDiscMarkedSection.regroupingSupportEq_evaluation
    {P : Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
    {y : M} {S T : Set M} {k : ℤ} (h : S = T)
    {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    (I' : ModelWithCorners ℝ F H') (embed : N → M)
    (d : GraphConstantDiscMarkedSection (p := p) P J y S k)
    (e : GraphDiscNativeEvaluation I' embed d.U d.map d.linearization) :
    GraphDiscNativeEvaluation I' embed (d.regroupingSupportEq h).U
      (d.regroupingSupportEq h).map (d.regroupingSupportEq h).linearization := by
  cases h
  exact e

/-- Restrict the original constant zero chart together with its actual
regular section. All physical and linear fields remain unchanged. -/
def GraphConstantDiscMarkedSection.regroupingRestrictOpen
    {P : Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
    {y : M} {support : Set M} {k : ℤ}
    (d : GraphConstantDiscMarkedSection (p := p) P J y support k)
    (V : Set (RealCompactDiscW1p (p := p) (fun _ : ℂ ↦ P)))
    (hV : IsOpen V) (h0 : 0 ∈ V) (hVD : V ⊆ d.U) :
    GraphConstantDiscMarkedSection (p := p) P J y support k := by
  let d' := d.toGraphDiscRegularSection.restrictOpen V hV h0 hVD
  let Q := {x : RealCompactDiscW1p (p := p) (fun _ : ℂ ↦ P) // d.residual x = 0}
  let Z := d.zeroChart.restr {x : Q | x.val ∈ V}
  have ho : IsOpen {x : Q | x.val ∈ V} := hV.preimage continuous_subtype_val
  have hZS : Z.source = {x : Q | x.val ∈ V} := by
    rw [OpenPartialHomeomorph.restr_source, ho.interior_eq, d.zeroChart_source]
    exact inter_eq_right.mpr (fun x hx ↦ hVD hx)
  exact {
    toGraphDiscRegularSection := d'
    kernelEvaluation := d.kernelEvaluation
    kernelEvaluation_raw := d.kernelEvaluation_raw
    zeroChart := Z
    zeroChart_source := hZS
    zeroChart_at_zero := d.zeroChart_at_zero
    zeroChart_physical := fun x hx z hz ↦
      d.zeroChart_physical x (by
        rw [d.zeroChart_source]
        apply hVD
        have hx' := hx
        rw [hZS] at hx'
        exact hx') z hz }

section Construction

variable {C A : Type} [FiniteDimensional ℝ E] [I.Boundaryless]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- A genuine original totally real brane and norm-preserving ambient
inclusion construct all constant-factor data on ONE physical section.
Only its open neighbourhood is restricted; there is no replacement map,
frame, residual, full derivative, constant kernel or native zero chart. -/
theorem exists_graphRegroupingConstantIntrinsicGeometry
    (e : E ≃L[ℝ] C) (hq : 2 < q)
    (J : SmoothAlmostComplexStructure I M) (B : BraneData I M)
    [IsManifold B.model ∞ B.carrier] [B.model.Boundaryless]
    (hB : IsTotallyRealEmbedding B.model I ∞
      (J.toContMDiff ⊤).almostComplexStructureAt B.embedding)
    (p₀ : B.carrier) (ι : M → A) (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι)
    (hnorm : ∀ (a : M) (v : TangentSpace I a),
      ‖mvfderiv I ι a v‖ = ‖tangentSpaceCastModel I a v‖) :
    let P : Submodule ℝ E := (mfderiv B.model I B.embedding p₀).range
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P J
        (B.embedding p₀) B.support (Module.finrank ℝ B.modelSpace),
      GraphDiscPhysicalGeometry B d.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation B.model B.embedding
        d.U d.map d.linearization) := by
  obtain ⟨d, ⟨c⟩, ⟨v⟩⟩ := exists_graphConstantDiscIntrinsicSection_of_totallyReal
    (F := B.modelSpace) (I' := B.model) e hq J B.embedding hB p₀
  obtain ⟨V, hV, h0, hVD, K, hK, hbound⟩ := c.exists_frameBounds e hq d ι hι hnorm
  let d' := d.regroupingRestrictOpen V hV h0 hVD
  refine ⟨d', ?_, ?_⟩
  · refine ⟨?_, ?_, K, hK, ?_⟩
    · intro x hx w hw z
      exact c.boundaryTangent e hq B hB.isSmoothEmbedding d (hVD hx.1) ⟨w, hw⟩ z
    · intro x hx ξ z hξ hraw w hw
      exact c.physicalVariation e hq d (hVD hx.1) z hξ hraw hw
    · intro x hx w hw z
      exact hbound x hx w hw z
  · exact ⟨v.restrictBase V hV h0⟩

end Construction

end JainFirst.NativeInterface.V2
