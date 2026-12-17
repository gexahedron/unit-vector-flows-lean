module

public import JainFirst.NativeInterface.Weights
public import JainFirst.NativeInterface.V2.Boundary
public import JainFirst.Floer.DiscPotential
public import JainFirst.Floer.StripClass
import all JainFirst.RelativeEvaluation

/-!
# V2 actual smoothing and gauge obligations

V1 map: `RelativeClass`, `twistedWeight`, `twistedWeight_add`,
`twistedWeight_of_class_sum`, `twistedWeight_disc` are unchanged, re-exported.
The new predicates bind their uses to actual native smoothings and configurations.
They do not assert that a gauge transport or a smoothing exists. No rejection lemma
for an identity gauge is appropriate: it is a valid witness. A wrong class/weight
identity fails the displayed universal equality at its counterexample.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Function Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.NativeInterface.V2

variable {E H M O k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} [Field k] [CharP k 2]
  (D : Geometry (form := form) L)
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
  (β₀ β₁ : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L a))
    (ModuleCat.of ℤ (Additive kˣ)) χ)

/-- The actual labelled mapping-cone one-chain at a native chord, including its two
labelled endpoints even for a self-pair. This is not an arbitrary normalization label. -/
@[no_expose] def chordEndChain (a b : O) (x : D.Generators a b) :
    ↥((JainFirst.polygonComplex (TopCat.of M) L).X 1) := by
  let time : C(StdSimplex ℝ (Fin 2), Floer.ChordInterval) :=
    ⟨fun q ↦ ⟨q.weights 1, q.weights_nonneg 1, q.weights_apply_le_one 1⟩,
      (StdSimplex.continuous_weights_apply ℝ 1).subtype_mk _⟩
  let lo : C(StdSimplex ℝ (Fin 1), L a) :=
    ContinuousMap.const _ ⟨x.val Floer.chordStart, x.property.1⟩
  let hi : C(StdSimplex ℝ (Fin 1), L b) :=
    ContinuousMap.const _ ⟨x.val Floer.chordFinish, x.property.2.1⟩
  exact inrX (JainFirst.labelledInclusion (TopCat.of M) L) 1
      (Floer.simplexChain (x.val.comp time)) +
    inlX (JainFirst.labelledInclusion (TopCat.of M) L) 0 1 rfl
      ((JainFirst.PolygonClass.side (X := TopCat.of M) L a 0).hom (Floer.simplexChain lo) -
        (JainFirst.PolygonClass.side (X := TopCat.of M) L b 0).hom (Floer.simplexChain hi))

/-- A normalization change is the coboundary of an actual degree-one cone cochain.
Its chord gauge is evaluation of that cochain on the actual end chain; the boundary
of every actual configuration is the sum of inputs minus output. These are explicit
chain-realization obligations, not hypotheses hidden in the coefficient formula. -/
@[no_expose] def ChordNormalizationRealization
    (g : ∀ a b, D.Generators a b → kˣ) : Prop :=
  ∃ cochain : ↥((JainFirst.polygonComplex (TopCat.of M) L).X 1) →ₗ[ℤ] Additive kˣ,
    (∀ B : RelativeClass L,
      JainFirst.PolygonClass.evaluate (X := TopCat.of M) L β₁ B =
        JainFirst.PolygonClass.evaluate (X := TopCat.of M) L β₀ B +
          cochain (JainFirst.PolygonClass.boundary (X := TopCat.of M) L B)) ∧
    (∀ a b (x : D.Generators a b),
      g a b x = Additive.toMul (cochain (chordEndChain D a b x))) ∧
    ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Configurations X x z),
      JainFirst.PolygonClass.boundary (X := TopCat.of M) L
        (D.configurationClass X x z u) =
          (∑ i, chordEndChain D (X i.castSucc) (X i.succ) (x i)) -
            chordEndChain D (X 0) (X (Fin.last n)) z

omit [CharP k 2] in
/-- An actual cochain normalization change leaves every attached-disc evaluation
unchanged. This proves potential-weight invariance without a global evaluation-submersion
hypothesis; geometric fibre finiteness remains separate. -/
theorem normalization_disc_evaluation_eq
    {g : ∀ a b, D.Generators a b → kˣ}
    (h : ChordNormalizationRealization D β₀ β₁ g) (a : O) (B : Floer.DiscClass (L a)) :
    (β₁ a).evaluate B = (β₀ a).evaluate B := by
  obtain ⟨cochain, hcochain, _⟩ := h
  have he := hcochain (JainFirst.PolygonClass.disc (X := TopCat.of M) L a B)
  rw [JainFirst.PolygonClass.boundary_disc, map_zero, add_zero] at he
  exact (JainFirst.PolygonClass.evaluate_disc (X := TopCat.of M) L β₁ a B).symm.trans
    (he.trans (JainFirst.PolygonClass.evaluate_disc (X := TopCat.of M) L β₀ a B))

/-- Chord-normalization transport on the actual native configurations, retaining all
integral classes. The same gauge is used in every arity, including unary counts. -/
def ChordGaugeTransportAcceptance (g : ∀ a b, D.Generators a b → kˣ) : Prop :=
  ChordNormalizationRealization D β₀ β₁ g ∧
    ∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Configurations X x z),
    twistedWeight L β₁ (D.configurationClass X x z u) =
      (g (X 0) (X (Fin.last n)) z)⁻¹ *
        twistedWeight L β₀ (D.configurationClass X x z u) *
          ∏ i, g (X i.castSucc) (X i.succ) (x i)

/-- All actual degree-one cochain changes of the chosen open-end normalization.
Unlike comparing two fixed `PolygonClass.evaluate` choices, this quantifier also covers
a different representative with the same relative brane lift. The changed evaluation
is constructed explicitly from the actual cone boundary; its chord gauge is computed
from the same cochain. Closed discs keep their actual brane evaluation. -/
@[no_expose] def AllNormalizationTransportAcceptance : Prop :=
  ∀ cochain : ↥((JainFirst.polygonComplex (TopCat.of M) L).X 1) →ₗ[ℤ] Additive kˣ,
    (∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Configurations X x z),
      let B := D.configurationClass X x z u
      Additive.toMul (JainFirst.PolygonClass.evaluate (X := TopCat.of M) L β₀ B +
        cochain (JainFirst.PolygonClass.boundary (X := TopCat.of M) L B)) =
        (Additive.toMul (cochain (chordEndChain D (X 0) (X (Fin.last n)) z)))⁻¹ *
          twistedWeight L β₀ B *
            ∏ i, Additive.toMul
              (cochain (chordEndChain D (X i.castSucc) (X i.succ) (x i)))) ∧
    ∀ a (B : Floer.DiscClass (L a)),
      JainFirst.PolygonClass.evaluate (X := TopCat.of M) L β₀
        (JainFirst.PolygonClass.disc (X := TopCat.of M) L a B) +
        cochain (JainFirst.PolygonClass.boundary (X := TopCat.of M) L
          (JainFirst.PolygonClass.disc (X := TopCat.of M) L a B)) = (β₀ a).evaluate B

/-- Potential invariance is about the actual evaluation fibres and the transported
brane lifts. Finiteness of those fibres is an explicit argument, never a sign convention. -/
def PotentialInvarianceAcceptance (J : O → SmoothAlmostComplexStructure I M)
    (μ : ∀ a, Floer.DiscClass (L a) → ℤ)
    (finiteFibres : ∀ a (p : L a), Finite (Floer.MaslovTwoEvaluationFiber (J a) (μ a) p)) :
    Prop :=
  letI := finiteFibres
  ∀ a (p : L a), Floer.discPotential (J a) (β₀ a) (μ a) p =
    Floer.discPotential (J a) (β₁ a) (μ a) p

/-- Class realization of an actual smoothing is required before evaluating its weight. -/
def SmoothingClassAcceptance {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (J : O → SmoothAlmostComplexStructure I M) (b : FullBuilding D J)
    (glue : ℝ → D.Configurations X x z) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ t ∈ Ioo (0 : ℝ) ε, D.configurationClass X x z (glue t) = b.class D J

omit [CharP k 2] in
/-- The smoothing weight is the actual full-building weight once class realization holds. -/
theorem smoothingWeight_eq {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (J : O → SmoothAlmostComplexStructure I M) (b : FullBuilding D J)
    (glue : ℝ → D.Configurations X x z) (ε : ℝ)
    (h : SmoothingClassAcceptance D X x z J b glue ε) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) ε) :
    twistedWeight L β₀ (D.configurationClass X x z (glue t)) =
      twistedWeight L β₀ (b.class D J) := congrArg _ (h.2 t ht)

end JainFirst.NativeInterface.V2
