module

public import JainFirst.Floer.GraphDiscEndpointAttachment
public import JainFirst.Floer.GraphVertexDiscEndpointCoverage
public import JainFirst.Floer.GraphStageDiscEndpointCoverage
import all JainFirst.Floer.GraphDiscEndpointAttachment
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.DiscPotential

/-!
# Complete original round graph-disc endpoint acceptance

Every original native Maslov-two evaluation fibre is covered by a single
retained section carrying the actual quotient chart, source orbits,
Fredholm derivative and index, intrinsic evaluation derivative, and all
three physical frame clauses.  This file assembles the original full
endpoint predicate for the graph vertex brane and every mixed edge stage.
-/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

local instance graphDiscEndpointAcceptanceSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

section Coverage

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : SmoothAlmostComplexStructure I M} {L : Set M}

/-- Full fibre coverage by retained physical sections implies exactly
the original endpoint acceptance, with no change of class or fibre. -/
theorem graphDiscEndpointAcceptance_of_retainedCoverage
    (brane : BraneData I M) (μ : DiscClass L → ℤ) (p₀ : L)
    (hs : brane.support = L) (hp : AdmissibleExponent p)
    (hcover : ∀ a : MaslovTwoEvaluationFiber J μ p₀,
      ∃ u : MarkedDisc (L := L) J 1 a.1.val,
        (Quotient.mk _ u : DiscModuli J 1 a.1.val) = a.2.val ∧
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        ∃ planes : ℂ → Submodule ℝ E,
          ∃ d : GraphDiscNativeMarkedSection (p := p) planes J u
              ((Module.finrank ℝ brane.modelSpace : ℤ) + 2),
            Nonempty (GraphDiscNativeEvaluation (X := d.normalization.slice.ker)
              brane.model brane.embedding (Subtype.val ⁻¹' d.U)
              (fun x z ↦ d.map x.val z)
              (d.linearization.comp d.normalization.slice.ker.subtypeL)) ∧
            GraphDiscEndpointGeometry brane d.toGraphDiscSection) :
    DiscEndpointAcceptance brane J μ p₀ p := by
  rw [discEndpointAcceptance_iff_charts]
  refine ⟨hs, hp, ?_⟩
  intro a
  obtain ⟨u, hu, hm, P, d, ⟨e⟩, hg⟩ := hcover a
  have heval : u.map.val.toFun 1 = p₀.val := by
    have h : DiscModuli.eval 0 (Quotient.mk _ u) = p₀ := hu ▸ a.2.property
    have hv := congrArg Subtype.val h
    change u.map.val.toFun (u.mark 0).val = p₀.val at hv
    simpa only [hm] using hv
  exact ⟨u, hu, hm, graphDiscEndpointChart_of_retainedSection brane d hg e p₀ heval⟩

end Coverage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The full original nonlinear/Fredholm endpoint contract for every
native Maslov-two fibre of the actual graph vertex brane. -/
theorem graphVertexDiscEndpointAcceptance (hq : 2 < q) (p₀ : G.vertexConstraint) :
    DiscEndpointAcceptance (graphBranes G φ Floer.V2.Label.vertex)
      (potentialProductStructure (Dart E)) (mixedStageDiscMaslov G φ none) p₀
      (q : ℝ≥0∞) := by
  have hqA : AdmissibleExponent (q : ℝ≥0∞) :=
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  apply graphDiscEndpointAcceptance_of_retainedCoverage
    (graphBranes G φ Floer.V2.Label.vertex) (mixedStageDiscMaslov G φ none) p₀
    (graphBranes_support G φ Floer.V2.Label.vertex) hqA
  exact exists_graphVertexNativeFibreEndpointSection_intrinsic G φ hq p₀

omit [DecidableEq V] in
/-- The full original nonlinear/Fredholm endpoint contract for every
mixed graph stage, including the original empty fibre of the fully
replaced stage and all active hemispheres of every remaining dart. -/
theorem graphStageDiscEndpointAcceptance (hq : 2 < q) (s : Finset E) (p₀ : edgeStage s) :
    DiscEndpointAcceptance (nativeStageBrane s) (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p₀ (q : ℝ≥0∞) := by
  have hqA : AdmissibleExponent (q : ℝ≥0∞) :=
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  apply graphDiscEndpointAcceptance_of_retainedCoverage
    (nativeStageBrane s) (mixedStageDiscMaslov G φ (some s)) p₀
    (nativeStageBrane_support s) hqA
  exact exists_graphStageNativeFibreEndpointSection_intrinsic G φ hq s p₀

end JainFirst.NativeInterface.V2
