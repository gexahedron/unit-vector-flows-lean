module

public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryGraph

/-!
# Explicit original strip coefficients at the actual disc limits

The native marked fibre containing the physical first disc is classified
using the same ordinary member's prescribed frozen round structure. This
identifies that disc's full integral class at its actual principal node.
Consequently the original unshifted source coefficients eventually equal
the paper's vertex monomial or the reciprocal coefficient of an unreplaced
edge. No class, model representative, coefficient equality or new generic
circulation is selected as an assumption.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryDiscBoundary

open Floer Floer.V4 GraphCoefficients StripCompactness NativeInterface.V2
  NativeSelectedStageFirstDisc
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "J₀" => potentialProductStructure (Dart E)

/-- Equality to the prescribed round structure preserves the original
full class and marked quotient while classifying the whole lower fibre. -/
def lowerRoundFibreEquiv
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hJ : J = J₀) (p : G.vertexConstraint) :
    MaslovTwoEvaluationFiber J (mixedStageDiscMaslov G φ none) p ≃ (V × Fin 3) := by
  subst J
  exact graphVertexNativeMaslovTwoFibreEquiv G φ p

theorem lowerRoundFibreEquiv_class
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hJ : J = J₀) (p : G.vertexConstraint)
    (q : MaslovTwoEvaluationFiber J (mixedStageDiscMaslov G φ none) p) :
    q.1.val = graphVertexDiscClass G φ
      (lowerRoundFibreEquiv G φ J hJ p q).1 (lowerRoundFibreEquiv G φ J hJ p q).2 p := by
  subst J
  exact graphVertexNativeMaslovTwoFibreEquiv_class G φ p q

/-- The corresponding original full upper fibre is classified by an
unreplaced physical dart and one of its two hemispheres. -/
def upperRoundFibreEquiv (stage : Finset E)
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hJ : J = J₀) (p : edgeStage stage) :
    MaslovTwoEvaluationFiber J (mixedStageDiscMaslov G φ (some stage)) p ≃
      (StageEquatorDart stage × Bool) := by
  subst J
  exact NativeGraphStage.maslovTwoFibreEquiv G φ stage p

theorem upperRoundFibreEquiv_class (stage : Finset E)
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hJ : J = J₀) (p : edgeStage stage)
    (q : MaslovTwoEvaluationFiber J (mixedStageDiscMaslov G φ (some stage)) p) :
    q.1.val = graphStageDiscClass stage
      (upperRoundFibreEquiv G φ stage J hJ p q).1.val.1
      (upperRoundFibreEquiv G φ stage J hJ p q).1.property
      (upperRoundFibreEquiv G φ stage J hJ p q).1.val.2
      (upperRoundFibreEquiv G φ stage J hJ p q).2 p := by
  subst J
  exact NativeGraphStage.maslovTwoFibreEquiv_class G φ stage p q

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {stage : Finset E}
  {input output : mixedStageChord G (P.data stage) stage}
  {u : ℕ → Strip (P.data stage) input output}
  (C : CriticalBoundaryProfile G u)

/-- An actual lower first-disc degeneration has the exact full vertex
insertion class at its principal node and the prescribed original vertex
monomial on the original source subsequence. -/
theorem firstLowerDisc_source_monomial
    {K : Type} [Field K] (f : E → Kˣ)
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      false C.point (2 * Real.pi))
    (d : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
      ((P.data stage).complexStructure.freezeSmooth 0))
    (hd : w.component = Sum.inr d) :
    ∃ (v : V) (i : Fin 3),
      d.val.relClass = graphVertexDiscClass G φ v i (principalNode G φ P C w d hd) ∧
      ∀ᶠ n in atTop,
        stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
          (f (φ v i).val.1) ^ 2 * (∏ j : Fin 3, f (φ v j).val.1)⁻¹ := by
  let node := principalNode G φ P C w d hd
  let q := firstDiscFibre G φ P C w d hd
  have hJ := OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P
    stage 0 (Or.inl rfl)
  let vi := lowerRoundFibreEquiv G φ _ hJ node q
  have hClass : d.val.relClass = graphVertexDiscClass G φ vi.1 vi.2 node :=
    lowerRoundFibreEquiv_class G φ _ hJ node q
  refine ⟨vi.1, vi.2, hClass, ?_⟩
  filter_upwards [firstDisc_source_coefficient G φ P C w d hd f] with n hn
  rw [stageStripWeight_stationary G φ f C.principalStrip C.principalStrip_stationary,
    one_mul, firstDiscFibre_class] at hn
  change stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
    ((unitBranes G φ f none).evaluate d.val.relClass).toMul at hn
  rw [unitBranes_vertex_weight G φ stage, hClass, stageVertexDiscUnitWeight_diagonal] at hn
  exact hn

/-- An actual upper first-disc degeneration lies on a genuinely
unreplaced edge. Its full original class and eventual source coefficient
are those of that edge's physical hemisphere at the retained node. -/
theorem firstUpperDisc_source_monomial
    {K : Type} [Field K] (f : E → Kˣ)
    (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
      true C.point (2 * Real.pi))
    (d : HolomorphicDisc (sphereProductModel (Dart E)) (edgeStage stage)
      ((P.data stage).complexStructure.freezeSmooth 1))
    (hd : w.component = Sum.inr d) :
    ∃ (e : E) (he : e ∉ stage) (side hemisphere : Bool),
      d.val.relClass = graphStageDiscClass stage e he side hemisphere
        (principalNode G φ P C w d hd) ∧
      ∀ᶠ n in atTop,
        stageStripWeight G φ f (u (C.subsequence (w.sub n))) = (f e)⁻¹ := by
  let node := principalNode G φ P C w d hd
  let q := firstDiscFibre G φ P C w d hd
  have hJ := OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P
    stage 1 (Or.inr rfl)
  let ek := upperRoundFibreEquiv G φ stage _ hJ node q
  have hClass : d.val.relClass = graphStageDiscClass stage ek.1.val.1 ek.1.property
      ek.1.val.2 ek.2 node := upperRoundFibreEquiv_class G φ stage _ hJ node q
  refine ⟨ek.1.val.1, ek.1.property, ek.1.val.2, ek.2, hClass, ?_⟩
  filter_upwards [firstDisc_source_coefficient G φ P C w d hd f] with n hn
  rw [stageStripWeight_stationary G φ f C.principalStrip C.principalStrip_stationary,
    one_mul, firstDiscFibre_class] at hn
  change stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
    ((unitBranes G φ f (some stage)).evaluate d.val.relClass).toMul at hn
  rw [unitBranes_stage_weight, hClass, stageUpperDiscUnitWeight_hemisphere] at hn
  exact hn

end JainFirst.Pairwise.NativeOrdinaryDiscBoundary
