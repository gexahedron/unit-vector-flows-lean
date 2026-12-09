module

public import JainFirst.Floer.GraphRegroupingPhysicalClauses
public import JainFirst.Floer.GraphDiscPhysicalGeometryRestriction
public import JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscPhysicalGeometryRestriction
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalOrbit
import all JainFirst.Floer.GraphDiscSlicedRegularSection
import all JainFirst.NativeInterface.V2.DiscEndpoints

/-!
# Assemble the original endpoint from one retained evaluated section

This is the final field assembly, not an endpoint construction premise
for the graph theorem. The concrete factor and regrouping theorems must
construct the supplied section, all three physical clauses and intrinsic
evaluation together. One open restriction retains their exact map,
frame, residual, full derivative, slice and original marked quotient.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local instance graphRegroupingEndpointSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

private theorem graphRegrouping_zeroChart_target
    {L : Set M} {J : SmoothAlmostComplexStructure I M}
    {a : DiscClass L} {u : MarkedDisc J 1 a}
    {P : ℂ → Submodule ℝ E} {κ : ℤ}
    (d : GraphDiscNativeMarkedSection (p := p) P J u κ) :
    (Quotient.mk _ u : DiscModuli J 1 a) ∈ d.zeroChart.target := by
  have hZeroSource : (⟨0, d.residual_zero⟩ :
      {x : d.normalization.slice.ker // d.residual x.val = 0}) ∈ d.zeroChart.source := by
    rw [d.zeroChart_source]
    exact d.core_subset d.zero_core
  have h := d.zeroChart.map_source hZeroSource
  rwa [d.zeroChart_at_zero] at h

private theorem graphRegrouping_actual_operator_fields
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : X → Y) (A : X →L[ℝ] Y) (hf : HasFDerivAt f A 0)
    (σ : X →L[ℝ] ℝ × ℝ) (o₀ o₁ : X) (k : ℤ)
    (h₀ : A o₀ = 0) (h₁ : A o₁ = 0)
    (hF : A.IsFredholm) (hI : A.index = k + 2)
    (hSF : (A.comp σ.ker.subtypeL).IsFredholm)
    (hSI : (A.comp σ.ker.subtypeL).index = k)
    (hS : Surjective (A.comp σ.ker.subtypeL))
    (eval : σ.ker → Z) (D : σ.ker →L[ℝ] Z) (he : HasFDerivAt eval D 0)
    (honto : ∀ z, ∃ x, (A.comp σ.ker.subtypeL) x = 0 ∧ D x = z) :
    let fixed := fderiv ℝ f 0
    let sliced := fixed.comp σ.ker.subtypeL
    let evaluation := fderiv ℝ eval 0
    HasFDerivAt f fixed 0 ∧ HasFDerivAt eval evaluation 0 ∧
      fixed o₀ = 0 ∧ fixed o₁ = 0 ∧ fixed.IsFredholm ∧ fixed.index = k + 2 ∧
      sliced.IsFredholm ∧ sliced.index = k ∧
      Surjective sliced ∧ ∀ z, ∃ x, sliced x = 0 ∧ evaluation x = z := by
  dsimp only
  rw [hf.fderiv, he.fderiv]
  exact ⟨hf, he, h₀, h₁, hF, hI, hSF, hSI, hS, honto⟩

/-- Full endpoint acceptance follows from physical geometry, native
marked quotient and intrinsic evaluation on the SAME constructed
section. The source chart is restricted once, with every other field
unchanged. -/
theorem graphRegrouping_endpointAcceptance_of_sections
    {L : Set M} (B : BraneData I M) (J : SmoothAlmostComplexStructure I M)
    (μ : DiscClass L → ℤ) (p₀ : L) (hSupport : B.support = L)
    (hp : JainFirst.NativeInterface.AdmissibleExponent p)
    (hSections : ∀ a : MaslovTwoEvaluationFiber J μ p₀,
      ∃ u : MarkedDisc J 1 a.1.val,
        (Quotient.mk _ u : DiscModuli J 1 a.1.val) = a.2.val ∧
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        ∃ P : ℂ → Submodule ℝ E,
          ∃ d : GraphDiscNativeMarkedSection (p := p) P J u
              ((Module.finrank ℝ B.modelSpace : ℤ) + 2),
            GraphRegroupingPhysicalClauses B
              d.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
            Nonempty (GraphDiscNativeEvaluation (X := d.normalization.slice.ker)
              B.model B.embedding (Subtype.val ⁻¹' d.U)
              (fun x z ↦ d.map x.val z)
              (d.linearization.comp d.normalization.slice.ker.subtypeL))) :
    DiscEndpointAcceptance (L := L) B J μ p₀ p := by
  refine ⟨hSupport, hp, ?_⟩
  intro a
  obtain ⟨u, hu, hm, P, d, hPhysical, ⟨e⟩⟩ := hSections a
  obtain ⟨V, hV, h0, hVD, hEval⟩ := e.exists_ambientRestriction
    d.normalization.slice.ker d.open_U (d.core_subset d.zero_core)
  let d' := d.restrictOpen V hV h0 hVD
  have hPhysical' : GraphRegroupingPhysicalClauses B
      d'.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
    refine ⟨fun x hx ↦ hPhysical.boundary_tangent x hx.2,
      fun x hx ↦ hPhysical.state_variation x hx.2, ?_⟩
    obtain ⟨C, hC, hbound⟩ := hPhysical.frame_bounds
    exact ⟨C, hC, fun x hx ↦ hbound x (hVD hx)⟩
  have hEvalPoint : DiscModuli.eval 0 (Quotient.mk _ u) = p₀ := by
    rw [hu]
    exact a.2.property
  have huPoint : u.map.val.toFun 1 = p₀.val := by
    have h := congrArg Subtype.val hEvalPoint
    change u.map.val.toFun (u.mark 0).val = p₀.val at h
    simpa only [hm] using h
  have hCentre : B.embedding e.centre = p₀.val :=
    e.centre_map.trans ((congrFun d.map_zero 1).trans huPoint)
  have hOrbit₀ := d'.toGraphDiscPhysicalSlicedSection.orbit_raw_physical (0 : Fin 2)
  have hOrbit₁ := d'.toGraphDiscPhysicalSlicedSection.orbit_raw_physical (1 : Fin 2)
  have hTarget : (Quotient.mk _ u : DiscModuli J 1 a.1.val) ∈ d'.zeroChart.target :=
    graphRegrouping_zeroChart_target d'
  refine ⟨u, hu, hm, P, d'.U, d'.core, d'.map, d'.frame, d'.residual,
    d'.normalization.slice, d'.normalization.orbit₀, d'.normalization.orbit₁,
    d'.open_U, d'.zero_core, d'.core_subset, d'.core_dense, d'.map_zero,
    d'.residual_smooth, d'.residual_zero, d'.tube,
    (fun x hx ↦ ⟨d'.core_smooth x hx, d'.residual_physical x hx⟩),
    hPhysical'.boundary_tangent, hPhysical'.state_variation, hPhysical'.frame_bounds,
    ?_, ?_, d'.normalization.slice₀, d'.normalization.slice₁,
    ⟨d'.zeroChart, d'.zeroChart_source, hTarget, ?_⟩,
    e.centre, e.evaluation, hCentre, ?_, ?_⟩
  · simpa [graphDiscNormalizationOrbit, graphDiscMarkedSource] using hOrbit₀
  · simpa [graphDiscNormalizationOrbit, graphDiscMarkedSource] using hOrbit₁
  · intro x hx hz
    exact d'.zeroChart_physical ⟨x, hz⟩ (by rw [d'.zeroChart_source]; exact hx)
  · intro x hx
    exact hEval x hx
  · obtain ⟨hF, hI, hS⟩ := d.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.sliced_regular
    exact graphRegrouping_actual_operator_fields d.residual d.linearization
      d.hasFDerivAt_zero d.normalization.slice d.normalization.orbit₀
      d.normalization.orbit₁ (Module.finrank ℝ B.modelSpace : ℤ)
      d.normalization.kernel₀ d.normalization.kernel₁ d.fredholm d.index_eq
      hF (by simpa only [add_sub_cancel_right] using hI) hS
      e.evaluation e.derivative e.hasFDerivAt_zero e.kernel_onto

end JainFirst.NativeInterface.V2
