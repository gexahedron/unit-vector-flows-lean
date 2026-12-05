module

public import JainFirst.Floer.GraphStageDiscEndpointFactors
public import JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Floer.GraphStageDiscNativeMarkedCoverage
public import JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
public import JainFirst.Pairwise.GraphStageNativeFibre
import all JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphStageDiscActiveMarkedReference
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Pairwise.GraphStageNativeFibre

/-!
# Physical endpoint coverage of every original mixed-stage fibre

The constructed section retains the original full integral class,
original marked conformal quotient point and original boundary evaluation.
The intrinsic evaluation and physical geometry belong to that same
retained section. Every active and inactive factor is constructed
internally, and the index is read in the original stage brane model.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance graphStageDiscEndpointCoverageSliceNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Every original mixed-stage Maslov-two evaluation-fibre point has
one mark-one representative and one retained section carrying its
original quotient, intrinsic evaluation and physical endpoint geometry. -/
theorem exists_graphStageNativeFibreEndpointSection {V : Type} [Fintype V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (s : Finset E) (p₀ : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u (2 * (Fintype.card E : ℤ) + 2),
          Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
            (nativeStageModel s) (nativeStageParam s)
            (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
            (D.linearization.comp D.normalization.slice.ker.subtypeL)) ∧
          GraphDiscEndpointGeometry (nativeStageBrane s) D.toGraphDiscSection := by
  rcases a with ⟨⟨B,hμ⟩,⟨a,ha⟩⟩
  obtain ⟨e,he,b,k,rfl⟩ :=
    (NativeGraphStage.maslovTwoClass_has_disc_iff G φ s B hμ p₀).1 ⟨a⟩
  let u := graphStageNativeMarkedReference s e he b k p₀
  have hquot : (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀)) = a := by
    apply (graphStageClassEvaluationHomeomorph s e he b k p₀).injective
    rw [graphStageClassEvaluationHomeomorph_apply, graphStageClassEvaluationHomeomorph_apply]
    exact (graphStageNativeMarkedReference_eval s e he b k p₀).trans ha.symm
  exact ⟨u, hquot, graphStageNativeMarkedReference_mark s e he b k p₀,
    graphStageDiscPlanes s e b p₀, exists_graphStageDiscEndpointSection hq s e he b k p₀⟩


/-- The same original mixed-stage endpoint in the actual stage brane
model, with full index dim(L)+2 and all physical clauses retained. -/
theorem exists_graphStageNativeFibreEndpointSection_intrinsic {V : Type} [Fintype V]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (s : Finset E) (p₀ : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        ∃ d : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u
          ((Module.finrank ℝ (nativeStageBrane s).modelSpace : ℤ) + 2),
          Nonempty (GraphDiscNativeEvaluation (X := d.normalization.slice.ker)
            (nativeStageBrane s).model (nativeStageBrane s).embedding
            (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
            (d.linearization.comp d.normalization.slice.ker.subtypeL)) ∧
          GraphDiscEndpointGeometry (nativeStageBrane s) d.toGraphDiscSection := by
  rw [graphDiscStageBrane_dimension, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨u, hu, hm, planes, d, he, hg⟩ :=
    exists_graphStageNativeFibreEndpointSection G φ hq s p₀ a
  refine ⟨u, hu, hm, planes, d, ?_, hg⟩
  simpa only [nativeStageBrane] using he

end JainFirst.NativeInterface.V2
