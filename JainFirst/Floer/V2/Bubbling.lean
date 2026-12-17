module

public import JainFirst.Floer.V2.MonotoneCounts
public import JainFirst.Floer.PolygonGluing
public import JainFirst.Floer.DiscPotential
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V2.MonotoneCounts
import all JainFirst.Floer.PolygonGluing
import all JainFirst.Floer.ModuliCount

/-!
# Boundary strata including stationary strips with a disc bubble

The positive-arity broken polygons and the Maslov-two discs through the endpoints of a
stationary strip are different boundary strata. The latter must be retained before weight
specialization. `StableBoundaryParity` and `BubbleCancellation` are explicit open geometric
inputs; their conjunction gives the uncurved weighted identity by a checked algebraic
reduction. It does not give the class-refined curved identity from the first interface.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- An actual rigid polygon contributing to a positive-arity operation. -/
abbrev PositiveRigid {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  {_u : D.Rigid X x z // n ≠ 0}

/-- Broken polygons involving two positive-arity operations. Nullary insertions are not
substitutes for stationary-strip bubbles. -/
abbrev PositiveBroken {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  Σ b : AInfinityBlock n,
    Σ y : D.Generators (b.innerPath X 0) (b.innerPath X (Fin.last b.length)),
      PositiveRigid D (b.innerPath X) (b.innerTuple X x) y ×
        PositiveRigid D (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z)

/-- The class of a positive broken building is the sum of its two actual polygon classes. -/
def positiveBrokenClass {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (p : PositiveBroken D X x z) : PolygonClass (TopCat.of M) L :=
  D.moduliClass _ _ _ p.2.2.1.val.val + D.moduliClass _ _ _ p.2.2.2.val.val

variable (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ j, DiscClass (L j) → ℤ)

/-- A Maslov-two bubble on either boundary of the stationary strip at `z`.
The equality of the two asymptotic chords is retained as a condition on the configuration. -/
def StationaryBubbleAt (X Y : O) (input output : D.Generators X Y) :=
  {_b : MaslovTwoEvaluationFiber (J X) (μ X) ⟨output.val chordStart, output.property.1⟩ ⊕
      MaslovTwoEvaluationFiber (J Y) (μ Y) ⟨output.val chordFinish, output.property.2.1⟩ //
    input = output}

/-- Stationary strips occur in the unary boundary. In other positive arities generic
regularity excludes the negative-dimensional main component of a disc-bubble building. -/
def StationaryBubbles : ∀ (n : ℕ) (X : Fin (n + 1) → O)
    (_x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (_z : D.Generators (X 0) (X (Fin.last n))), Type
  | 1, X, x, z => StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z
  | _, _, _, _ => PEmpty

/-- The class of the actual attached disc; the stationary strip contributes zero. -/
def stationaryBubbleClass : ∀ (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    StationaryBubbles D J μ n X x z → PolygonClass (TopCat.of M) L
  | 1, X, _, _, b => match b.val with
      | .inl u => (PolygonClass.disc (X := TopCat.of M) L (X 0)).hom u.1.val
      | .inr u => (PolygonClass.disc (X := TopCat.of M) L (X 1)).hom u.1.val
  | 0, _, _, _, b => b.elim
  | _ + 2, _, _, _, b => b.elim

/-- The actual boundary configurations before weighting. -/
abbrev StableEnds {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  PositiveBroken D X x z ⊕ StationaryBubbles D J μ n X x z

/-- Addition of polygon classes for a break, and the disc class for a stationary bubble. -/
def stableEndClass {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    StableEnds D J μ X x z → PolygonClass (TopCat.of M) L :=
  Sum.elim (positiveBrokenClass D X x z)
    (stationaryBubbleClass D J μ n X x z)

/-- The corrected set underlying a classwise compactification. -/
abbrev StableCompactification {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : PolygonClass (TopCat.of M) L) :=
  D.OneDimensionalPolygons X x z B ⊕
    {e : StableEnds D J μ X x z // stableEndClass D J μ X x z e = B}

/-- A compact one-manifold with the full stable boundary, including disc bubbles.
This is a topological gluing input; constructing its Gromov topology and proving compatibility
with the domain perturbations are additional analytic obligations, not part of this predicate. -/
def BubbleInclusiveGluing : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : PolygonClass (TopCat.of M) L),
    let S := StableCompactification D J μ X x z B
    ∃ top : TopologicalSpace S, letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) S, letI := charts
        CompactSpace S ∧ T2Space S ∧
        IsOpenEmbedding (Sum.inl : D.OneDimensionalPolygons X x z B → S) ∧
        DenseRange (Sum.inl : D.OneDimensionalPolygons X x z B → S) ∧
        (𝓡∂ 1).boundary S = range (Sum.inr :
          {e : StableEnds D J μ X x z // stableEndClass D J μ X x z e = B} → S)

/-- Every class fibre of the full stable boundary has even cardinality. -/
def StableBoundaryParity : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : PolygonClass (TopCat.of M) L),
    Even (Nat.card {e : StableEnds D J μ X x z // stableEndClass D J μ X x z e = B})

/-- Boundary parity of a compact one-manifold applies to the bubble-inclusive boundary. -/
theorem stableBoundaryParity_of_gluing (h : BubbleInclusiveGluing D J μ) :
    StableBoundaryParity D J μ := by
  intro n hn X x z B
  obtain ⟨top, charts, hCompact, hT2, _, _, hb⟩ := h n hn X x z B
  let S := StableCompactification D J μ X x z B
  let : TopologicalSpace S := top
  let : ChartedSpace (EuclideanHalfSpace 1) S := charts
  let : CompactSpace S := hCompact
  let : T2Space S := hT2
  rw [Nat.card_congr (Equiv.ofInjective (Sum.inr :
    {e : StableEnds D J μ X x z // stableEndClass D J μ X x z e = B} → S)
      Sum.inr_injective), Nat.card_coe_set_eq, ← hb]
  exact ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one

variable [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
      Finite (StationaryBubbles D J μ n X x z)]

private theorem classCount_sum {Λ A B : Type} [Finite A] [Finite B]
    (f : A → Λ) (g : B → Λ) :
    modTwoClassCount (Sum.elim f g) = modTwoClassCount f + modTwoClassCount g := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [modTwoClassCount]
  rw [Subsingleton.elim (Fintype.ofFinite (A ⊕ B)) (inferInstance : Fintype (A ⊕ B))]
  exact Fintype.sum_sum_type _

private theorem classCount_eq_sum {A Λ : Type} [Finite A] [Fintype A] (f : A → Λ) :
    modTwoClassCount f = ∑ a : A, AddMonoidAlgebra.single (f a) 1 := by
  unfold modTwoClassCount
  rw [Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A)]

private theorem classCount_equiv {A B Λ : Type} [Finite A] [Finite B]
    (e : A ≃ B) (f : B → Λ) :
    modTwoClassCount (fun a ↦ f (e a)) = modTwoClassCount f := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [classCount_eq_sum]
  exact e.sum_comp (fun b ↦ AddMonoidAlgebra.single (f b) (1 : ZMod 2))

omit [∀ X Y, Fintype (D.Generators X Y)] in
private theorem positiveCoeff_eq_count {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    (positiveClassCounts D).coeff n X x z =
      modTwoClassCount (fun u : PositiveRigid D X x z ↦ D.moduliClass X x z u.val.val) := by
  classical
  by_cases hn : n = 0
  · let : IsEmpty (PositiveRigid D X x z) := ⟨fun u ↦ u.property hn⟩
    simp [positiveClassCounts, hn, modTwoClassCount]
  · rw [show (positiveClassCounts D).coeff n X x z = D.counts.coeff n X x z from
        ite_eq_right hn]
    let e : PositiveRigid D X x z ≃ D.Rigid X x z :=
      Equiv.subtypeUnivEquiv fun _ ↦ hn
    exact (classCount_equiv e (fun u ↦ D.moduliClass X x z u.val)).symm

/-- The polynomial count of the actual stationary-strip bubble configurations. -/
def bubbleCount {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :=
  modTwoClassCount (stationaryBubbleClass D J μ n X x z)

/-- The two positive-arity count factors enumerate exactly the positive broken polygons. -/
theorem positiveQuadratic_eq_broken {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    (positiveClassCounts D).quadraticCoefficient X x z =
      modTwoClassCount (positiveBrokenClass D X x z) := by
  classical
  let (m : ℕ) (Y : Fin (m + 1) → O)
      (y : ∀ i : Fin m, D.Generators (Y i.castSucc) (Y i.succ))
      (w : D.Generators (Y 0) (Y (Fin.last m))) : Fintype (PositiveRigid D Y y w) :=
    Fintype.ofFinite _
  unfold FloerCountData.quadraticCoefficient
  simp only [positiveCoeff_eq_count, classCount_eq_sum, Fintype.sum_sigma,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, one_mul, positiveBrokenClass]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  exact Finset.sum_comm

/-- Stable boundary parity gives the classwise relation with an explicit bubble term. -/
theorem positiveQuadratic_add_bubbles (h : StableBoundaryParity D J μ) {n : ℕ}
    (hn : 0 < n)
    (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    (positiveClassCounts D).quadraticCoefficient X x z + bubbleCount D J μ X x z = 0 := by
  rw [positiveQuadratic_eq_broken, bubbleCount, ← classCount_sum]
  apply AddMonoidAlgebra.coeff_injective
  ext B
  rw [modTwoClassCount_apply]
  exact ZMod.natCast_eq_zero_iff_even.mpr (h n hn X x z B)

variable {k : Type} [Field k] [CharP k 2]
  (w : ↥(PolygonClass (TopCat.of M) L) →+ Additive kˣ)

/-- The weighted bubble contributions cancel. This property is about the actual disc
evaluation fibres above; its proof uses equal disc potentials at the two chord endpoints. -/
def BubbleCancellation : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    FloerCountData.weightSpecialization w (bubbleCount D J μ X x z) = 0

/-- The uncurved identity is obtained after weighting and bubble cancellation.
Neither an unweighted curved identity nor a strict cochain unit is assumed. -/
theorem weightedBoundary_of_stableBoundary (h : StableBoundaryParity D J μ)
    (hbubble : BubbleCancellation D J μ w) : WeightedBoundary D w := by
  intro n X x z
  by_cases hn : n = 0
  · subst n
    classical
    unfold FloerCountData.quadraticCoefficient
    apply Finset.sum_eq_zero
    intro b _
    have hl : b.length = 0 := by
      have hb : b.1.val < 1 := b.1.isLt
      change b.1.val = 0
      omega
    simp only [monotoneCounts, FloerCountData.map, positiveClassCounts, hl,
      ite_true, map_zero, zero_mul, Finset.sum_const_zero]
  have hs := congrArg (FloerCountData.weightSpecialization w)
    (positiveQuadratic_add_bubbles D J μ h (Nat.pos_of_ne_zero hn) X x z)
  simp only [map_add, map_zero, hbubble n X x z, add_zero] at hs
  simpa only [monotoneCounts, FloerCountData.quadraticCoefficient, FloerCountData.map,
    map_sum, map_mul] using hs

end JainFirst.Floer.V2
