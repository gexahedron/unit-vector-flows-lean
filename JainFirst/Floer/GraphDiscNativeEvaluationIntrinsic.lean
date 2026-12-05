module

public import JainFirst.Floer.GraphVertexDiscIntrinsicEvaluationCoverage
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationCoverage
public import JainFirst.Floer.GraphDiscMarkedIntrinsic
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
set_option maxHeartbeats 900000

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
          Nonempty (GraphDiscNativeEvaluation
            (graphBranes G φ Floer.V2.Label.vertex).model
            (graphBranes G φ Floer.V2.Label.vertex).embedding
            (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
            (d.linearization.comp d.normalization.slice.ker.subtypeL)) := by
  simpa only [graphDiscVertexBrane_dimension, Nat.cast_mul, Nat.cast_ofNat] using
    exists_graphVertexNativeFibreIntrinsicSection G φ hq p₀ a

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
          Nonempty (GraphDiscNativeEvaluation (nativeStageBrane s).model
            (nativeStageBrane s).embedding (Subtype.val ⁻¹' d.U)
            (fun x z ↦ d.map x.val z)
            (d.linearization.comp d.normalization.slice.ker.subtypeL)) := by
  simpa only [graphDiscStageBrane_dimension, Nat.cast_mul, Nat.cast_ofNat] using
    exists_graphStageNativeFibreIntrinsicSection G φ hq s p₀ a

end JainFirst.NativeInterface.V2
