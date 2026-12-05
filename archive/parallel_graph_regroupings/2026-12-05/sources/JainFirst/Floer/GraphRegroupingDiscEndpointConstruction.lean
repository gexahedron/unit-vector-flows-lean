module

public import JainFirst.Floer.GraphRegroupingEndpointAssembly
public import JainFirst.Floer.GraphRegroupingVertexGeometryCoverage
public import JainFirst.Floer.GraphRegroupingStageGeometryCoverage
public import JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-! Complete original round graph-disc endpoints.  These conclusions
construct the physical clauses, original full-class marked quotient and
intrinsic evaluation together on one section.  No endpoint geometry,
evaluation-rank or regularity certificate is an input. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Full endpoint acceptance for every original graph-vertex Maslov-two
fibre, in the original graph brane and its original intrinsic atlas. -/
theorem graphRegroupingVertexDiscEndpointAcceptance (hq : 2 < q)
    (p₀ : G.vertexConstraint) :
    DiscEndpointAcceptance (L := G.vertexConstraint)
      (graphBranes G φ Floer.V2.Label.vertex) (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p₀ (q : ℝ≥0∞) := by
  apply graphRegrouping_endpointAcceptance_of_sections
    (graphBranes G φ Floer.V2.Label.vertex) (potentialProductStructure (Dart E))
    (mixedStageDiscMaslov G φ none) p₀
    (graphBranes_support G φ Floer.V2.Label.vertex)
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  intro a
  rw [graphDiscVertexBrane_dimension, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨u, hu, hm, planes, d, hPhysical, hEvaluation⟩ :=
    exists_graphRegroupingVertexNativeFibreGeometrySection G φ hq p₀ a
  exact ⟨u, hu, hm, planes, d, hPhysical, by
    simpa only [graphBranes] using hEvaluation⟩

omit [DecidableEq V] in
/-- Full endpoint acceptance at every mixed stage, including the empty
and fully replaced stages, for the actual original native-stage brane. -/
theorem graphRegroupingStageDiscEndpointAcceptance (hq : 2 < q)
    (s : Finset E) (p₀ : edgeStage s) :
    DiscEndpointAcceptance (L := edgeStage s) (nativeStageBrane s)
      (potentialProductStructure (Dart E)) (mixedStageDiscMaslov G φ (some s))
      p₀ (q : ℝ≥0∞) := by
  apply graphRegrouping_endpointAcceptance_of_sections
    (nativeStageBrane s) (potentialProductStructure (Dart E))
    (mixedStageDiscMaslov G φ (some s)) p₀ (nativeStageBrane_support s)
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  intro a
  rw [graphDiscStageBrane_dimension, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨u, hu, hm, planes, d, hPhysical, hEvaluation⟩ :=
    exists_graphRegroupingStageNativeFibreGeometrySection G φ hq s p₀ a
  exact ⟨u, hu, hm, planes, d, hPhysical, by
    simpa only [nativeStageBrane] using hEvaluation⟩

end JainFirst.NativeInterface.V2
