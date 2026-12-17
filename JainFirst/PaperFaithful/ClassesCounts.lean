module

public import JainFirst.PaperFaithful.ReducedConstruction
public import JainFirst.Floer.V2.BubblePotentials
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.V2.BubblePotentials
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.Cards.NormalizationBase
import all JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
import all JainFirst.Floer.V4.CountFunctor
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData

/-!
# Same-datum bridges for the three assertion classes

These deductions use the actual isolated quotient points of `D`, their integral polygon
classes, and the actual Maslov-two evaluation fibres at chord endpoints. No finiteness of
nullary polygon moduli is requested. The compactification and its boundary identification
are explicit open hypotheses; the count equations are conclusions.

Audit CE03/CE04 (construction-existence), AD02 (adaptation). The compactification predicate
used here is the existing V2 topological predicate. Its identification with an exhaustive
native Gromov compactification is a separate CE05/CE06 obligation, not proved here.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators Classical ContDiff Manifold Topology

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

set_option allowUnsafeReducibility true

attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

section Geometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (fR : PositiveRigidFiniteness D)

/-- CE03/AD02, construction-existence/adaptation: the actual regular Fredholm index
formula implies parity of the actual positive counts, without assuming `CountParity`. -/
theorem countParity_of_regular_index (A : V4.AnalyticData D)
    (hreg : V4.Regularity D A) (hindex : V4.IndexGrading D A) : CountParity D fR := by
  intro n X x z hz
  cases n with
  | zero => exact (hz rfl).elim
  | succ n =>
    let := fR n X x z
    have hne : Nonempty (D.Rigid X x z) := by
      by_contra h
      let : IsEmpty (D.Rigid X x z) := ⟨fun u ↦ h ⟨u⟩⟩
      exact hz (by simp [positiveClassCounts, modTwoClassCount])
    obtain ⟨q, hq⟩ := hne
    obtain ⟨u, hu⟩ := Quotient.exists_rep q
    have hind := hindex n X x z u
    have hzero := (hreg n X x z q hq u hu).2.2.2
    rw [hzero] at hind
    have he : (0 : ZMod 2) =
        (∑ j, D.degree (X j.castSucc) (X j.succ) (x j)) -
          D.degree (X 0) (X (Fin.last (n + 1))) z + 2 - (n + 1 : ℕ) := by
      simpa using hind
    push_cast at he ⊢
    linear_combination he

include fR in
/-- CE04, construction-existence: only positive rigid fibres are needed for the boundary. -/
theorem positiveRigidFinite (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Finite (V2.PositiveRigid D X x z) := by
  cases n with
  | zero =>
    let : IsEmpty (V2.PositiveRigid D X x z) := ⟨fun u ↦ u.property rfl⟩
    infer_instance
  | succ n =>
    let := fR n X x z
    infer_instance

private theorem classCount_sum' {Λ A B : Type} [Finite A] [Finite B]
    (f : A → Λ) (g : B → Λ) :
    modTwoClassCount (Sum.elim f g) = modTwoClassCount f + modTwoClassCount g := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [modTwoClassCount]
  rw [Subsingleton.elim (Fintype.ofFinite (A ⊕ B)) (inferInstance : Fintype (A ⊕ B))]
  exact Fintype.sum_sum_type _

private theorem classCount_sum_formula {A Λ : Type} [Finite A] [Fintype A] (f : A → Λ) :
    modTwoClassCount f = ∑ a : A, AddMonoidAlgebra.single (f a) 1 := by
  unfold modTwoClassCount
  rw [Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A)]

private theorem positiveCoeff_eq_count' {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    let := positiveRigidFinite D fR n X x z
    (positiveClassCounts D fR).coeff n X x z =
      modTwoClassCount (fun u : V2.PositiveRigid D X x z ↦ D.moduliClass X x z u.val.val) := by
  cases n with
  | zero =>
    let : IsEmpty (V2.PositiveRigid D X x z) := ⟨fun u ↦ u.property rfl⟩
    simp [positiveClassCounts, modTwoClassCount]
  | succ n =>
    let := fR n X x z
    let e : V2.PositiveRigid D X x z ≃ D.Rigid X x z :=
      Equiv.subtypeUnivEquiv fun _ ↦ Nat.succ_ne_zero n
    exact (V4.modTwoClassCount_equiv e (D.moduliClass X x z ∘ Subtype.val)).symm

variable [∀ X Y, Fintype (D.Generators X Y)]

include fR in
/-- CE04, construction-existence: the actual positive broken building set is finite. -/
theorem positiveBrokenFinite {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Finite (V2.PositiveBroken D X x z) := by
  let : ∀ _n X x z, Finite (V2.PositiveRigid D X x z) := positiveRigidFinite D fR
  unfold V2.PositiveBroken
  infer_instance

/-- AD02, adaptation: positive count convolution enumerates the actual two-piece buildings.
Unlike the old V2 lemma, this requires finiteness only in positive arity. -/
theorem positiveQuadratic_eq_actualBroken {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    let : ∀ _n X x z, Finite (V2.PositiveRigid D X x z) :=
    positiveRigidFinite D fR
    (positiveClassCounts D fR).quadraticCoefficient X x z =
      modTwoClassCount (V2.positiveBrokenClass D X x z) := by
  let : ∀ _n X x z, Finite (V2.PositiveRigid D X x z) :=
    positiveRigidFinite D fR
  let (m : ℕ) (Y : Fin (m + 1) → O)
      (y : ∀ i : Fin m, D.Generators (Y i.castSucc) (Y i.succ))
      (w : D.Generators (Y 0) (Y (Fin.last m))) : Fintype (V2.PositiveRigid D Y y w) :=
    Fintype.ofFinite _
  unfold FloerCountData.quadraticCoefficient
  simp only [positiveCoeff_eq_count', classCount_sum_formula, Fintype.sum_sigma,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, one_mul, V2.positiveBrokenClass]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

variable (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ j, DiscClass (L j) → ℤ)
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
      Finite (V2.StationaryBubbles D J μ n X x z)]

/-- CE06/AD02, construction-existence/adaptation: manifold boundary parity gives the
class-labelled relation, including both stationary-strip bubble ends, on the same `D`. -/
theorem positiveQuadratic_add_actualBubbles (hglue : V2.BubbleInclusiveGluing D J μ)
    {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    (positiveClassCounts D fR).quadraticCoefficient X x z +
      V2.bubbleCount D J μ X x z = 0 := by
  let : ∀ _n X x z, Finite (V2.PositiveRigid D X x z) :=
    positiveRigidFinite D fR
  rw [positiveQuadratic_eq_actualBroken, V2.bubbleCount, ← classCount_sum']
  apply AddMonoidAlgebra.coeff_injective
  ext B
  rw [modTwoClassCount_apply]
  exact ZMod.natCast_eq_zero_iff_even.mpr
    (V2.stableBoundaryParity_of_gluing D J μ hglue n hn X x z B)

end Geometry

section RingBoundary

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (fR : PositiveRigidFiniteness D)
  [∀ X Y, Fintype (D.Generators X Y)]
  (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ j, DiscClass (L j) → ℤ)
  [∀ j (p : L j), Finite (MaslovTwoEvaluationFiber (J j) (μ j) p)]
  {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ)

omit [∀ X Y, Fintype (D.Generators X Y)] in
/-- CE04, construction-existence: endpoint fibre finiteness gives actual bubble finiteness. -/
theorem stationaryBubblesFinite (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    Finite (V2.StationaryBubbles D J μ n X x z) := by
  cases n with
  | zero => exact inferInstanceAs (Finite PEmpty)
  | succ n =>
    cases n with
    | zero =>
      change Finite (V2.StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z)
      unfold V2.StationaryBubbleAt
      infer_instance
    | succ n => exact inferInstanceAs (Finite PEmpty)

/-- AD02, adaptation: the endpoint weight sum uses actual Maslov-two discs, over the
same coefficient ring as the mixed matrices, including the critical completion. -/
def ringEndpointPotential (j : O) (p : L j) : R :=
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber (J j) (μ j) p)
  ∑ u : MaslovTwoEvaluationFiber (J j) (μ j) p,
    ↑(Additive.toMul (w ((PolygonClass.disc (X := TopCat.of M) L j).hom u.1.val)) : Rˣ)

private theorem ringWeight_classCount {A : Type} [Finite A] [Fintype A]
    (f : A → PolygonClass (TopCat.of M) L) :
    ringWeightSpecialization w (modTwoClassCount f) =
      ∑ a : A, ↑(Additive.toMul (w (f a)) : Rˣ) := by
  rw [classCount_sum_formula, map_sum]
  simp [ringWeightSpecialization]

omit [∀ X Y, Fintype (D.Generators X Y)] in
/-- AD02, adaptation: the actual stationary bubble count is the sum of the two endpoint
disc potentials, with the diagonal chord constraint retained. No strict unit is used. -/
theorem ringBubbleCount_unary (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X 1)) :
    letI := stationaryBubblesFinite D J μ
    ringWeightSpecialization w (V2.bubbleCount D J μ X x z) =
      if x 0 = z then
        ringEndpointPotential J μ w (X 0) ⟨z.val chordStart, z.property.1⟩ +
          ringEndpointPotential J μ w (X 1) ⟨z.val chordFinish, z.property.2.1⟩
      else 0 := by
  let := stationaryBubblesFinite D J μ
  let A := MaslovTwoEvaluationFiber (J (X 0)) (μ (X 0))
    ⟨z.val chordStart, z.property.1⟩
  let B := MaslovTwoEvaluationFiber (J (X 1)) (μ (X 1))
    ⟨z.val chordFinish, z.property.2.1⟩
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let : Finite (V2.StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z) := by
    change Finite (V2.StationaryBubbles D J μ 1 X x z)
    infer_instance
  let := Fintype.ofFinite (V2.StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z)
  let := Fintype.ofFinite (V2.StationaryBubbles D J μ 1 X x z)
  by_cases hx : x 0 = z
  · rw [ite_eq_left hx]
    change ringWeightSpecialization w
      (modTwoClassCount (V2.stationaryBubbleClass D J μ 1 X x z)) = _
    rw [ringWeight_classCount]
    let e : V2.StationaryBubbleAt D J μ (X 0) (X 1) (x 0) z ≃ A ⊕ B :=
      Equiv.subtypeUnivEquiv fun _ ↦ hx
    let f : A ⊕ B → R := Sum.elim
      (fun u ↦ ↑(Additive.toMul
        (w ((PolygonClass.disc (X := TopCat.of M) L (X 0)).hom u.1.val)) : Rˣ))
      (fun u ↦ ↑(Additive.toMul
        (w ((PolygonClass.disc (X := TopCat.of M) L (X 1)).hom u.1.val)) : Rˣ))
    calc
      _ = ∑ v : A ⊕ B, f v := by
        apply Fintype.sum_equiv e
        intro b
        obtain ⟨v, hv⟩ := b
        cases v <;> rfl
      _ = _ := by rw [Fintype.sum_sum_type]; rfl
  · let : IsEmpty (V2.StationaryBubbles D J μ 1 X x z) := ⟨fun b ↦ hx b.property⟩
    simp [V2.bubbleCount, modTwoClassCount, hx]

/-- CE06/AD02, construction-existence/adaptation: gluing of the same moduli gives the
weighted unary convolution. This precedes the scalar-square matrix identity. -/
theorem ringQuadratic_unary_of_gluing (hglue : V2.BubbleInclusiveGluing D J μ)
    (X : Fin 2 → O)
    (x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X 1)) :
    (ringMonotoneCounts D fR w).quadraticCoefficient X x z =
      if x 0 = z then
        ringEndpointPotential J μ w (X 0) ⟨z.val chordStart, z.property.1⟩ +
          ringEndpointPotential J μ w (X 1) ⟨z.val chordFinish, z.property.2.1⟩
      else 0 := by
  let := stationaryBubblesFinite D J μ
  have h := congrArg (ringWeightSpecialization w)
    (positiveQuadratic_add_actualBubbles D fR J μ hglue (by decide : 0 < 1) X x z)
  have hmap : ringWeightSpecialization w
      ((positiveClassCounts D fR).quadraticCoefficient X x z) =
      (ringMonotoneCounts D fR w).quadraticCoefficient X x z := by
    simp only [ringMonotoneCounts, FloerCountData.quadraticCoefficient, FloerCountData.map,
      map_sum, map_mul]
  rw [map_add, map_zero, hmap, ringBubbleCount_unary] at h
  exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero _).symm)

/-- AD02, adaptation: all higher ring-valued quadratic coefficients vanish from the
actual bubble-inclusive compactification. Stationary strips occur only in arity one. -/
theorem ringQuadratic_higher_of_gluing (hglue : V2.BubbleInclusiveGluing D J μ)
    (n : ℕ) (X : Fin (n + 3) → O)
    (x : ∀ i : Fin (n + 2), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 2)))) :
    (ringMonotoneCounts D fR w).quadraticCoefficient X x z = 0 := by
  let := stationaryBubblesFinite D J μ
  have h := congrArg (ringWeightSpecialization w)
    (positiveQuadratic_add_actualBubbles D fR J μ hglue (by omega : 0 < n + 2) X x z)
  have hz : V2.bubbleCount D J μ X x z = 0 := by
    let : IsEmpty (V2.StationaryBubbles D J μ (n + 2) X x z) :=
      inferInstanceAs (IsEmpty PEmpty)
    simp [V2.bubbleCount, modTwoClassCount]
  simpa only [hz, add_zero, ringMonotoneCounts, FloerCountData.quadraticCoefficient,
    FloerCountData.map, map_sum, map_mul, map_zero] using h

/-- CE06/AD02, construction-existence/adaptation: equal endpoint potentials cancel the
actual bubble sums and give the ring boundary identity; no such identity is assumed. -/
theorem ringWeightedBoundary_of_gluing (hglue : V2.BubbleInclusiveGluing D J μ)
    (heq : ∀ X Y (z : D.Generators X Y),
      ringEndpointPotential J μ w X ⟨z.val chordStart, z.property.1⟩ =
        ringEndpointPotential J μ w Y ⟨z.val chordFinish, z.property.2.1⟩) :
    RingWeightedBoundary D fR w := by
  intro n X x z
  cases n with
  | zero =>
    unfold FloerCountData.quadraticCoefficient
    apply Finset.sum_eq_zero
    intro b _
    have hl : b.length = 0 := by have hb := b.1.isLt; change b.1.val = 0; omega
    apply Finset.sum_eq_zero
    intro y _
    have hz : (ringMonotoneCounts D fR w).coeff b.length
        (b.innerPath X) (b.innerTuple X x) y = 0 := by
      have hz' : ∀ (k : ℕ), k = 0 → ∀ (Y : Fin (k + 1) → O)
          (a : ∀ i : Fin k, D.Generators (Y i.castSucc) (Y i.succ))
          (v : D.Generators (Y 0) (Y (Fin.last k))),
          (ringMonotoneCounts D fR w).coeff k Y a v = 0 := by
        intro k hk
        subst k
        exact fun _ _ _ ↦ map_zero _
      exact hz' b.length hl _ _ y
    rw [hz, zero_mul]
  | succ n =>
    cases n with
    | zero =>
      rw [ringQuadratic_unary_of_gluing D fR J μ w hglue]
      split_ifs
      · change ringEndpointPotential J μ w (X 0) ⟨z.val chordStart, z.property.1⟩ +
          ringEndpointPotential J μ w (X 1) ⟨z.val chordFinish, z.property.2.1⟩ = 0
        rw [heq (X 0) (X 1) z]
        exact CharTwo.add_self_eq_zero _
      · rfl
    | succ n => exact ringQuadratic_higher_of_gluing D fR J μ w hglue n X x z

private theorem ringCurvature_zero (X : O) :
    ((ringMonotoneCounts D fR w).operations D.degree).curvature X = 0 := by
  change (ringMonotoneCounts D fR w).operations D.degree 0 ![X] (fun i ↦ i.elim0) = 0
  rw [FloerCountData.operations_apply]
  have hz (x : ∀ i : Fin 0, D.Generators ((![X]) i.castSucc) ((![X]) i.succ)) :
      (ringMonotoneCounts D fR w).generatorValue ![X] x = 0 := by
    ext z
    rw [FloerCountData.generatorValue_apply]
    exact map_zero _
  simp only [hz, smul_zero, Finset.sum_const_zero]

/-- AD02, adaptation: higher gluing identities extend from actual chord tuples to
arbitrary cochains by multilinearity, retaining precisely the ring-valued operations. -/
theorem ringPositiveStasheff_higher_of_gluing (hglue : V2.BubbleInclusiveGluing D J μ)
    (n : ℕ) (X : Fin (n + 3) → O)
    (x : ∀ i : Fin (n + 2), D.Generators (X i.castSucc) (X i.succ) →₀ R) :
    let Q := FloerCountData.cochainQuiver (R := R) D.degree
    let m := (ringMonotoneCounts D fR w).operations D.degree
    m.positiveStasheff X (fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)) = 0 := by
  let c := ringMonotoneCounts D fR w
  have hm : (c.operations D.degree).stasheff X = 0 := by
    apply Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne)
    intro a
    simp only [Finsupp.coe_basisSingleOne, zero_apply]
    exact (c.stasheff_on_generators D.degree X a).trans (by
      dsimp only [c]
      rw [show (∑ z : D.Generators (X 0) (X (Fin.last (n + 2))),
          (ringMonotoneCounts D fR w).quadraticCoefficient X a z •
            Finsupp.single z (1 : R)) = 0 from by
        apply Finset.sum_eq_zero
        intro z _
        rw [ringQuadratic_higher_of_gluing D fR J μ w hglue]
        exact zero_smul R _]
      exact map_zero _)
  have he := congrArg (fun f ↦ f x) hm
  rw [ParityLinearQuiver.Operations.stasheff_eq_positive _ _ _
    (ringCurvature_zero D fR w)] at he
  exact he

/-- AD02, adaptation: the honest mixed positive equations follow from actual higher
compactifications on the decorated datum, rather than being an assumed residual field. -/
theorem mixedPositiveStasheff_of_gluing {P : Type} (T : O) (j : P → O)
    (hglue : V2.BubbleInclusiveGluing D J μ) :
    V4.MixedPositiveStasheff D fR w T j := by
  intro n X a x
  let Y : Fin (n + 3) → O := Fin.cons T (j ∘ X)
  let b : ∀ i : Fin (n + 2), D.Generators (Y i.castSucc) (Y i.succ) →₀ R :=
    Fin.cases a x
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  have hb : (fun i ↦ Q.ι (Y i.castSucc) (Y i.succ) (b i)) =
      Fin.cons (Q.ι T (j (X 0)) a)
        (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i)) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  have h := ringPositiveStasheff_higher_of_gluing D fR J μ w hglue n Y b
  dsimp only at h ⊢
  rw [hb] at h
  exact h

omit [CharP R 2] in
private theorem positiveUnary' {Q : ParityLinearQuiver R O} (m : Q.Operations)
    (X Y : O) (a : Q.hom X Y) :
    m.positiveStasheff ![X, Y] ![Q.ι X Y a] =
      Q.ι X Y (m.differential X Y (m.differential X Y a)) := by
  rw [ParityLinearQuiver.Operations.positiveStasheff, Fin.sum_univ_one]
  change (∑ p : Fin 1, m.insertion ![X, Y] ⟨1, p⟩ ![Q.ι X Y a]) = _
  rw [Fin.sum_univ_one, ParityLinearQuiver.Operations.insertion_apply]
  let b : AInfinityBlock 1 := ⟨1, 0⟩
  have hi : b.innerPath ![X, Y] = ![X, Y] := by
    funext i
    fin_cases i <;> rfl
  have ho : b.outerPath ![X, Y] = ![X, Y] := by
    funext i
    fin_cases i <;> rfl
  have hx : b.innerInputs ![Q.ι X Y a] = ![Q.ι X Y a] := by
    funext i
    fin_cases i
    rfl
  have hr (v : Q.ambient) : b.replaceInputs ![Q.ι X Y a] v = ![v] := by
    funext i
    fin_cases i
    rfl
  change m.extend (b.outerPath ![X, Y])
    (b.replaceInputs ![Q.ι X Y a] (m.extend (b.innerPath ![X, Y])
      (b.innerInputs ![Q.ι X Y a]))) = _
  rw [hi, ho, hx, hr]
  exact (congrArg (fun v : Q.ambient ↦ m.extend ![X, Y] ![v])
    (ParityLinearQuiver.Operations.extend_one (Q := Q) m X Y a)).trans
      (ParityLinearQuiver.Operations.extend_one (Q := Q) m X Y (m.differential X Y a))

/-- AD02, adaptation: the full unary count operator squares to the sum of actual
endpoint potentials. This is proved on each chord and extended linearly. -/
theorem ringUnarySquare_of_gluing (hglue : V2.BubbleInclusiveGluing D J μ)
    (potential : O → R)
    (hpot : ∀ X (p : L X), ringEndpointPotential J μ w X p = potential X)
    (X Y : O) (a : D.Generators X Y →₀ R) :
    let m := (ringMonotoneCounts D fR w).operations D.degree
    m.differential X Y (m.differential X Y a) = (potential X + potential Y) • a := by
  let c := ringMonotoneCounts D fR w
  let Q := FloerCountData.cochainQuiver (R := R) D.degree
  let m := c.operations D.degree
  have hgen (z : D.Generators X Y) :
      m.differential X Y (m.differential X Y (Finsupp.single z 1)) =
        (potential X + potential Y) • Finsupp.single z 1 := by
    let x : ∀ i : Fin 1, D.Generators ((![X, Y]) i.castSucc) ((![X, Y]) i.succ) :=
      Fin.snoc (fun i ↦ i.elim0) z
    have h := c.stasheff_on_generators D.degree ![X, Y] x
    rw [ParityLinearQuiver.Operations.stasheff_eq_positive _ _ _
      (ringCurvature_zero D fR w)] at h
    have hx : (fun i : Fin 1 ↦ Q.ι ((![X, Y]) i.castSucc) ((![X, Y]) i.succ)
        (Finsupp.single (x i) 1)) = ![Q.ι X Y (Finsupp.single z 1)] := by
      funext i
      fin_cases i
      rfl
    rw [hx, positiveUnary'] at h
    have hv := Q.inclusion_injective X Y h
    change m.differential X Y (m.differential X Y (Finsupp.single z 1)) = _ at hv
    rw [hv]
    have hc (y : D.Generators X Y) : c.quadraticCoefficient ![X, Y] x y =
        if z = y then potential X + potential Y else 0 := by
      rw [ringQuadratic_unary_of_gluing D fR J μ w hglue, hpot, hpot]
      rfl
    simp [hc, ite_smul, add_smul]
  have he : m.differential X Y ∘ₗ m.differential X Y =
      (potential X + potential Y) • LinearMap.id := by
    apply (Finsupp.basisSingleOne : Module.Basis (D.Generators X Y) R _).ext
    intro z
    exact hgen z
  exact LinearMap.congr_fun he a

private theorem unaryEntry (T Y : O) (a z : D.Generators T Y) :
    ((ringMonotoneCounts D fR w).operations D.degree).differential T Y
      (Finsupp.single a 1) z = mixedUnaryCoefficient D fR w T Y a z := by
  let x : ∀ i : Fin 1, D.Generators ((![T, Y]) i.castSucc) ((![T, Y]) i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) a
  erw [ParityLinearQuiver.Operations.differential, MultilinearMap.curryRight_apply]
  have he : (Fin.snoc (fun i : Fin 0 ↦ i.elim0) (Finsupp.single a (1 : R))) =
      fun i : Fin 1 ↦ Finsupp.single (x i) 1 := by
    funext i
    fin_cases i
    rfl
  erw [he, FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]
  rfl

omit [∀ X Y, Fintype (D.Generators X Y)] in
private theorem unaryDegree (hdegree : CountParity D fR) (T Y : O)
    (a z : D.Generators T Y) (h : mixedUnaryCoefficient D fR w T Y a z ≠ 0) :
    D.degree T Y z = D.degree T Y a + 1 := by
  let x : ∀ i : Fin 1, D.Generators ((![T, Y]) i.castSucc) ((![T, Y]) i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) a
  have hd := FloerCountData.respectsParity_map (positiveClassCounts D fR)
    (ringWeightSpecialization w) hdegree 1 ![T, Y] x z h
  have hs : (∑ i : Fin 1, D.degree _ _ (x i)) = D.degree T Y a := by
    rw [Fin.sum_univ_one]
    rfl
  rw [hs] at hd
  exact hd

private def parityOperator (T Y : O) :
    Module.End R ((MixedGenerator D T Y 0 →₀ R) × (MixedGenerator D T Y 1 →₀ R)) :=
  ((mixedDifferential D fR w T Y 1 0).comp
    (LinearMap.snd R _ _)).prod
      ((mixedDifferential D fR w T Y 0 1).comp (LinearMap.fst R _ _))

omit [CharP R 2] in
private theorem paritySingleZero (T Y : O) (a : MixedGenerator D T Y 0) :
    V4.AlgebraFunctor.mixedParityEquiv (R := R) D T Y (Finsupp.single a.val 1) =
      (Finsupp.single a 1, 0) := by
  apply Prod.ext <;> ext z
  · change (Finsupp.single a.val (1 : R)) z.val = (Finsupp.single a (1 : R)) z
    simp [Finsupp.single_apply, Subtype.ext_iff]
  · change (Finsupp.single a.val (1 : R)) z.val = 0
    have h : a.val ≠ z.val := by
      intro h
      have he := a.property
      rw [h, z.property] at he
      exact one_ne_zero he
    simp [h]

omit [CharP R 2] in
private theorem paritySingleOne (T Y : O) (a : MixedGenerator D T Y 1) :
    V4.AlgebraFunctor.mixedParityEquiv (R := R) D T Y (Finsupp.single a.val 1) =
      (0, Finsupp.single a 1) := by
  apply Prod.ext <;> ext z
  · change (Finsupp.single a.val (1 : R)) z.val = 0
    have h : a.val ≠ z.val := by
      intro h
      have he := a.property
      rw [h, z.property] at he
      exact zero_ne_one he
    simp [h]
  · change (Finsupp.single a.val (1 : R)) z.val = (Finsupp.single a (1 : R)) z
    simp [Finsupp.single_apply, Subtype.ext_iff]

private theorem parityOperator_comm (hdegree : CountParity D fR) (T Y : O)
    (a : D.Generators T Y →₀ R) :
    V4.AlgebraFunctor.mixedParityEquiv D T Y
        (((ringMonotoneCounts D fR w).operations D.degree).differential T Y a) =
      parityOperator D fR w T Y (V4.AlgebraFunctor.mixedParityEquiv D T Y a) := by
  let e := V4.AlgebraFunctor.mixedParityEquiv (R := R) D T Y
  let d := ((ringMonotoneCounts D fR w).operations D.degree).differential T Y
  have he : e.toLinearMap.comp d = (parityOperator D fR w T Y).comp e.toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    intro b
    simp only [Finsupp.coe_basisSingleOne]
    rcases parity_cases (D.degree T Y b) with hb | hb
    · change e (d (Finsupp.single b 1)) = parityOperator D fR w T Y (e _)
      rw [paritySingleZero D T Y ⟨b, hb⟩]
      apply Prod.ext <;> ext z
      · change d (Finsupp.single b 1) z.val = _
        simp only [parityOperator, LinearMap.prod_apply]
        rw [unaryEntry]
        by_contra hn
        have hz := unaryDegree D fR w hdegree T Y b z.val hn
        rw [hb, z.property, zero_add] at hz
        exact zero_ne_one hz
      · change d (Finsupp.single b 1) z.val =
          mixedDifferential D fR w T Y 0 1 (Finsupp.single ⟨b, hb⟩ 1) z
        rw [unaryEntry]
        simp [mixedDifferential, Finsupp.linearCombination_single, Finset.sum_apply',
          Finsupp.single_apply]
    · change e (d (Finsupp.single b 1)) = parityOperator D fR w T Y (e _)
      rw [paritySingleOne D T Y ⟨b, hb⟩]
      apply Prod.ext <;> ext z
      · change d (Finsupp.single b 1) z.val =
          mixedDifferential D fR w T Y 1 0 (Finsupp.single ⟨b, hb⟩ 1) z
        rw [unaryEntry]
        simp [mixedDifferential, Finsupp.linearCombination_single, Finset.sum_apply',
          Finsupp.single_apply]
      · change d (Finsupp.single b 1) z.val = _
        simp only [parityOperator, LinearMap.prod_apply]
        rw [unaryEntry]
        by_contra hn
        have hz := unaryDegree D fR w hdegree T Y b z.val hn
        rw [hb, z.property, CharTwo.add_self_eq_zero] at hz
        exact one_ne_zero hz
  exact LinearMap.congr_fun he a

/-- AD02, adaptation: actual unary gluing and the actual index parity imply both mixed
matrix scalar-square equations. The factorization identity is a conclusion. -/
theorem mixedScalarSquare_of_gluing (hdegree : CountParity D fR)
    (hglue : V2.BubbleInclusiveGluing D J μ) (potential : O → R)
    (hpot : ∀ X (p : L X), ringEndpointPotential J μ w X p = potential X)
    (T Y : O) : MixedScalarSquare D fR w T Y (potential T + potential Y) := by
  let e := V4.AlgebraFunctor.mixedParityEquiv (R := R) D T Y
  let δ := parityOperator D fR w T Y
  have hs (a : (MixedGenerator D T Y 0 →₀ R) × (MixedGenerator D T Y 1 →₀ R)) :
      δ (δ a) = (potential T + potential Y) • a := by
    obtain ⟨b, rfl⟩ := e.surjective a
    rw [← parityOperator_comm D fR w hdegree, ← parityOperator_comm D fR w hdegree,
      ringUnarySquare_of_gluing D fR J μ w hglue potential hpot, map_smul]
  constructor
  · apply LinearMap.ext
    intro a
    ext z
    exact congrArg (fun v ↦ v.1 z) (hs (a, 0))
  · apply LinearMap.ext
    intro a
    ext z
    exact congrArg (fun v ↦ v.2 z) (hs (0, a))

end RingBoundary

section Relabel

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : O → Set M}
  (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ j, DiscClass (L j) → ℤ)
  [fdisc : ∀ a (p : L a), Finite (MaslovTwoEvaluationFiber (J a) (μ a) p)]
  {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (j : P → O)

omit [CharP R 2] in
/-- DS01/AD02, adaptation, discharged: relabelling a support leaves the actual endpoint
disc sum unchanged. Both characters evaluate the very same inserted integral disc class. -/
theorem ringEndpointPotential_pullback (a : P) (p : L (j a)) :
    letI : ∀ a (p : (L ∘ j) a),
      Finite (MaslovTwoEvaluationFiber ((J ∘ j) a) (μ (j a)) p) :=
      fun a p ↦ by
        simpa only [Function.comp_apply] using
          (fdisc (j a) p)
    ringEndpointPotential (L := L ∘ j) (J ∘ j) (fun a ↦ μ (j a)) (w.comp (pullbackClassMap j)) a p =
      ringEndpointPotential J μ w (j a) p := by
  let : ∀ a (p : (L ∘ j) a),
      Finite (MaslovTwoEvaluationFiber ((J ∘ j) a) (μ (j a)) p) :=
    fun a p ↦ by
      simpa only [Function.comp_apply] using
        (fdisc (j a) p)
  unfold ringEndpointPotential
  apply Finset.sum_congr rfl
  intro u _
  have hd := ConcreteCategory.congr_hom
    (normalizationRelabel_disc (X := TopCat.of M) L j a) u.1.val
  exact congrArg (fun B ↦ (Additive.toMul (w B) : Rˣ).val) hd

end Relabel

end JainFirst.PaperFaithful
