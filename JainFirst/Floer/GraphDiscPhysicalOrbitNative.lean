module

public import JainFirst.Floer.GraphVertexDiscPhysicalOrbit
public import JainFirst.Floer.GraphStageDiscPhysicalOrbit
public import JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.Floer.GraphDiscBraneDimensions

/-!
# Full native graph-disc physical source slices in original brane dimensions

Both the vertex and every intermediate stage are quantified over their
entire original native Maslov-two evaluation fibre. The representative,
full relative class, source mark, physical section and full derivative
are retained together. The index is the intrinsic dimension of the same
native brane plus two, as required by the paper's round-disc lemma.
-/

public noncomputable section

open Function Manifold Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Full Fredholmness and index dim(L_V)+2 at every original native
vertex-disc evaluation-fibre point, on its actual retained section. -/
theorem exists_graphVertexNativeFibrePhysicalSection_intrinsic (hq : 2 < q)
    (p : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u.map.val.toFun G.vertexConstraint
          ((Module.finrank ℝ (graphBranes G φ Floer.V2.Label.vertex).modelSpace : ℤ) + 2)) := by
  simpa only [graphDiscVertexBrane_dimension, Nat.cast_mul, Nat.cast_ofNat] using
    exists_graphVertexNativeFibrePhysicalSlicedSection G φ hq p a

omit [DecidableEq V] in
/-- Full Fredholmness and index dim(L_s)+2 at every original native
stage-disc evaluation-fibre point, including the protected empty stage. -/
theorem exists_graphStageNativeFibrePhysicalSection_intrinsic (hq : 2 < q)
    (s : Finset E) (p : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u.map.val.toFun (edgeStage s)
          ((Module.finrank ℝ (nativeStageBrane s).modelSpace : ℤ) + 2)) := by
  simpa only [graphDiscStageBrane_dimension, Nat.cast_mul, Nat.cast_ofNat] using
    exists_graphStageNativeFibrePhysicalSlicedSection G φ hq s p a

end JainFirst.NativeInterface.V2
