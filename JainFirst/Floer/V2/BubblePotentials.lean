module

public import JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.ModuliCount

/-!
# Cancellation of the actual stationary-strip bubble terms

The two boundary components contribute the disc potentials at the endpoints of the same
chord. Their sum vanishes in characteristic two when these potentials agree. The weighted
uncurved relation therefore follows from stable gluing, without a classwise cancellation
claim for the discs and without strict units.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped BigOperators Classical ContDiff Manifold

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ j, DiscClass (L j) → ℤ)
  {k : Type} [Field k] [CharP k 2]
  (w : ↥(PolygonClass (TopCat.of M) L) →+ Additive kˣ)

/-- The actual weighted Maslov-two evaluation count through a given point. -/
def endpointPotential (j : O) (p : L j) [Finite (MaslovTwoEvaluationFiber (J j) (μ j) p)] :
    k :=
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber (J j) (μ j) p)
  ∑ u : MaslovTwoEvaluationFiber (J j) (μ j) p,
    ↑(Additive.toMul (w ((PolygonClass.disc (X := TopCat.of M) L j).hom u.1.val)) : kˣ)

omit [CharP k 2] in
/-- For the common evaluation supplied by the branes, the endpoint sum is exactly the
disc potential defined from their actual relative lifts. -/
theorem endpointPotential_eq_discPotential
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
    (β : ∀ j, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L j))
      (ModuleCat.of ℤ (Additive kˣ)) χ)
    (j : O) (p : L j) [Finite (MaslovTwoEvaluationFiber (J j) (μ j) p)] :
    endpointPotential J μ (PolygonClass.evaluate (X := TopCat.of M) L β).toAddMonoidHom j p =
      discPotential (J j) (β j) (μ j) p := by
  unfold endpointPotential discPotential
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg (fun a : Additive kˣ ↦ (↑(Additive.toMul a) : k))
    (PolygonClass.evaluate_disc (X := TopCat.of M) L β j u.1.val)

private theorem weight_classCount {A : Type} [Finite A] [Fintype A]
    (f : A → PolygonClass (TopCat.of M) L) :
    FloerCountData.weightSpecialization w (modTwoClassCount f) =
      ∑ a : A, ↑(Additive.toMul (w (f a)) : kˣ) := by
  rw [modTwoClassCount, Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A),
    map_sum]
  simp only [FloerCountData.weightSpecialization_single, map_one, one_mul]

private theorem classCount_empty {A Λ : Type} [Finite A] [IsEmpty A] (f : A → Λ) :
    modTwoClassCount f = 0 := by
  simp [modTwoClassCount]

variable [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
      Finite (StationaryBubbles D J μ n X x z)]
  [∀ X Y (z : D.Generators X Y), Finite (MaslovTwoEvaluationFiber (J X) (μ X)
    ⟨z.val chordStart, z.property.1⟩)]
  [∀ X Y (z : D.Generators X Y), Finite (MaslovTwoEvaluationFiber (J Y) (μ Y)
    ⟨z.val chordFinish, z.property.2.1⟩)]

omit [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)] in
/-- A stationary-strip boundary term is the sum of the two actual endpoint potentials.
It is absent if the incoming and outgoing chords differ. -/
theorem weightedBubbleCount_unary (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X 1)) :
    FloerCountData.weightSpecialization w (bubbleCount D J μ X x z) =
      if x 0 = z then
        endpointPotential J μ w (X 0) ⟨z.val chordStart, z.property.1⟩ +
          endpointPotential J μ w (X 1) ⟨z.val chordFinish, z.property.2.1⟩
      else 0 := by
  classical
  let A := MaslovTwoEvaluationFiber (J (X 0)) (μ (X 0))
    ⟨z.val chordStart, z.property.1⟩
  let B := MaslovTwoEvaluationFiber (J (X 1)) (μ (X 1))
    ⟨z.val chordFinish, z.property.2.1⟩
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let : Finite (StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z) := by
    change Finite (StationaryBubbles D J μ 1 X x z)
    infer_instance
  let := Fintype.ofFinite (StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z)
  let := Fintype.ofFinite (StationaryBubbles D J μ 1 X x z)
  by_cases hx : x 0 = z
  · rw [ite_eq_left hx]
    change FloerCountData.weightSpecialization w
      (modTwoClassCount (stationaryBubbleClass D J μ 1 X x z)) = _
    rw [weight_classCount]
    let e : StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z ≃ A ⊕ B :=
      Equiv.subtypeUnivEquiv fun _ ↦ hx
    let f : A ⊕ B → k := Sum.elim
      (fun u ↦ ↑(Additive.toMul
        (w ((PolygonClass.disc (X := TopCat.of M) L (X 0)).hom u.1.val)) : kˣ))
      (fun u ↦ ↑(Additive.toMul
        (w ((PolygonClass.disc (X := TopCat.of M) L (X 1)).hom u.1.val)) : kˣ))
    calc
      _ = ∑ v : A ⊕ B, f v := by
        apply Fintype.sum_equiv e
        intro b
        obtain ⟨v, hv⟩ := b
        cases v <;> rfl
      _ = _ := by
        rw [Fintype.sum_sum_type]
        rfl
  · let : IsEmpty (StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z) :=
      ⟨fun b ↦ hx b.property⟩
    let : IsEmpty (StationaryBubbles D J μ 1 X x z) :=
      inferInstanceAs (IsEmpty (StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z))
    rw [bubbleCount, classCount_empty, map_zero, ite_eq_right hx]

/-- Equality of the actual endpoint disc potentials on every pair of branes. -/
def EqualEndpointPotentials : Prop :=
  ∀ X Y (z : D.Generators X Y),
    endpointPotential J μ w X ⟨z.val chordStart, z.property.1⟩ =
      endpointPotential J μ w Y ⟨z.val chordFinish, z.property.2.1⟩

omit [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)] in
/-- Bubble cancellation is derived from equal actual disc potentials after weighting. -/
theorem bubbleCancellation_of_equalPotentials (heq : EqualEndpointPotentials D J μ w) :
    BubbleCancellation D J μ w := by
  intro n X x z
  cases n with
  | zero =>
    let : IsEmpty (StationaryBubbles D J μ 0 X x z) := inferInstanceAs (IsEmpty PEmpty)
    rw [bubbleCount, classCount_empty, map_zero]
  | succ n =>
    cases n with
    | zero =>
      rw [weightedBubbleCount_unary]
      split_ifs
      · rw [heq (X 0) (X 1) z, ← two_mul, CharTwo.two_eq_zero, zero_mul]
      · rfl
    | succ n =>
      let : IsEmpty (StationaryBubbles D J μ (n + 2) X x z) :=
        inferInstanceAs (IsEmpty PEmpty)
      rw [bubbleCount, classCount_empty, map_zero]

/-- The monotone uncurved boundary identity is a consequence of full stable gluing
and equal endpoint disc potentials. -/
theorem weightedBoundary_of_gluing_of_equalPotentials
    (hglue : BubbleInclusiveGluing D J μ) (heq : EqualEndpointPotentials D J μ w) :
    WeightedBoundary D w :=
  weightedBoundary_of_stableBoundary D J μ w
    (stableBoundaryParity_of_gluing D J μ hglue)
    (bubbleCancellation_of_equalPotentials D J μ w heq)

end JainFirst.Floer.V2
