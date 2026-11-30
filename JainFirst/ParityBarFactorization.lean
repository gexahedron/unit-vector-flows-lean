module

public import JainFirst.ParityBarSuffix
public import JainFirst.OneSidedTwistedComplex
public import JainFirst.ClosedOpenGeneration
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.ParityTwoSidedBar

/-!
# Finite suffix equations and the Cardy generation argument

For the finite bar construction, the proposed intermediate object is the sum of
copies of `A` indexed by a homogeneous, ordered basis of suffixes. Its twisting
entries are the scalar suffix differential and the first-letter deletion. The
incoming row is the cut after the first letter, and the outgoing column keeps only
one-letter suffixes.

The theorems in this file reduce factorization of the actual bar evaluation to the
explicit equations for these matrices and the realization of twisted cochains in
the triangulated category. The suffix equations are hypotheses.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators ZeroObject

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w d c q h t

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q₀ : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q₀) (A : O)

section SuffixTwist

variable (X : O) {N l : ℕ}
  (b : Module.Basis (Fin l) K (suffixes (Q := Q₀) X A X N))
  (s : Fin l → ZMod 2) (unit : Q₀.hom A A)
  (hTri : ∀ i j, j ≤ i → suffixTwisting X A X C b unit i j = 0)
  (hDegree : ∀ i j, suffixTwisting X A X C b unit i j ∈
    (Q₀.grading A A).piece (1 + s j - s i))
  (hMC : ∀ i j, OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
    (suffixTwisting X A X C b unit) i j = 0)

/-- The suffix matrix defines a twisted complex once its triangular, degree and
Maurer–Cartan equations have been verified. -/
def suffixTwistedComplex : C.OneSidedTwistedComplex where
  length := l
  label _ := A
  shift := s
  δ := suffixTwisting X A X C b unit
  triangular := hTri
  degree := hDegree
  equation := hMC

/-- The incoming row of the proposed finite bar factorization. -/
def suffixIncoming (z : Chains (Q := Q₀) X A X) :
    OneSidedTwistedComplex.HomCochains (OneSidedTwistedComplex.single C X 0)
      (suffixTwistedComplex C A X b s unit hTri hDegree hMC) :=
  fun _ j ↦ suffixInput X A X b z j

/-- The outgoing column of the proposed finite bar factorization. -/
def suffixOutgoing : OneSidedTwistedComplex.HomCochains
    (suffixTwistedComplex C A X b s unit hTri hDegree hMC)
    (OneSidedTwistedComplex.single C X 0) :=
  fun i _ ↦ suffixOutput X A X N (b i)

end SuffixTwist

/-- Closed even twisted Hom cochains, using the local twisted differential. -/
def closedEven (T S : C.OneSidedTwistedComplex) :
    Submodule K (OneSidedTwistedComplex.HomCochains T S) :=
  T.homPiece S 0 ⊓ LinearMap.ker (OneSidedTwistedComplex.homDifferential T S)

/-- The twisted binary operation through an intermediate twisted complex with single
unshifted outer objects. Only the intermediate twisting entries contribute. -/
def composeThrough (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : OneSidedTwistedComplex.HomCochains (OneSidedTwistedComplex.single C X 0) T)
    (g : OneSidedTwistedComplex.HomCochains T (OneSidedTwistedComplex.single C Y 0)) :
    Q₀.hom X Y :=
  Q₀.π X Y <|
    ∑ k : Fin (T.length + 1), ∑ p : Fin (k.val + 1) → Fin T.length,
      let vertices := Fin.cons X (Fin.snoc (T.label ∘ p) Y)
      let first := Q₀.ι X (T.label (p 0)) (f (0 : Fin 1) (p 0))
      let last := Q₀.ι (T.label (p (Fin.last k.val))) Y (g (p (Fin.last k.val)) (0 : Fin 1))
      let twists := fun j : Fin k.val ↦
        Q₀.ι (T.label (p j.castSucc)) (T.label (p j.succ)) (T.δ (p j.castSucc) (p j.succ))
      C.m.extend vertices (Fin.cons first (Fin.snoc twists last))

/-- The finite suffix equations required to factor the length-`N` bar evaluation.
They specify the ordered basis, the twisting equations, the two closed even maps,
and the equality with evaluation on finite bar cycles. -/
def SuffixEquations (X : O) (unit : Q₀.hom A A) (N : ℕ) : Prop :=
  ∃ (l : ℕ) (b : Module.Basis (Fin l) K (suffixes (Q := Q₀) X A X N))
    (s : Fin l → ZMod 2)
    (hTri : ∀ i j, j ≤ i → suffixTwisting X A X C b unit i j = 0)
    (hDegree : ∀ i j, suffixTwisting X A X C b unit i j ∈
      (Q₀.grading A A).piece (1 + s j - s i))
    (hMC : ∀ i j, OneSidedTwistedComplex.maurerCartan C (fun _ : Fin l ↦ A)
      (suffixTwisting X A X C b unit) i j = 0),
    let S := OneSidedTwistedComplex.single C X 0
    let T := suffixTwistedComplex C A X b s unit hTri hDegree hMC
    let g := suffixOutgoing C A X b s unit hTri hDegree hMC
    g ∈ closedEven C T S ∧
      ∀ z : cyclesZero C X A X, z.val ∈ lengthFiltration X A X N →
        let f := suffixIncoming C A X b s unit hTri hDegree hMC z.val
        f ∈ closedEven C S T ∧ composeThrough C X X T f g = evaluate C X A X z.val

/-- Regard a closed even original cochain as a cohomology class of degree zero. -/
def evenCycleClass (X : O)
    (z : ((Q₀.grading X X).piece 0 ⊓ C.Cycles X X : Submodule K (Q₀.hom X X))) :
    C.HomCohomologyZero X X :=
  ⟨C.cohomologyClass X X ⟨z.val, z.property.2⟩,
    C.mem_cohomologyGrading_iff.mpr ⟨⟨z.val, z.property.2⟩, z.property.1, rfl⟩⟩

private def evaluatedEvenCycle (X : O) (z : cyclesZero C X A X) :
    ((Q₀.grading X X).piece 0 ⊓ C.Cycles X X : Submodule K (Q₀.hom X X)) :=
  ⟨evaluate C X A X z.val,
    evaluate_mem_piece C X A X z.property.1, (evaluateCycles C X A X z).property⟩

private theorem evenCycleClass_evaluatedEvenCycle (X : O) (z : cyclesZero C X A X) :
    evenCycleClass C X (evaluatedEvenCycle C A X z) =
      evaluateHomology C X A X (homologyClass C X A X z) := by
  apply Subtype.ext
  rw [evaluateHomology_class]
  rfl

section Realization

variable {D : Type d} [Category.{c} D] [Preadditive D] [Linear K D]
  (realize : C.OneSidedTwistedComplex → D)
  (twistedClass : ∀ T S : C.OneSidedTwistedComplex,
    closedEven C T S → (realize T ⟶ realize S))
  (originalClass : ∀ X : O, C.HomCohomologyZero X X →ₗ[K]
    (realize (OneSidedTwistedComplex.single C X 0) ⟶
      realize (OneSidedTwistedComplex.single C X 0)))
  (hComposition : ∀ (X : O) (T : C.OneSidedTwistedComplex)
    (f : closedEven C (OneSidedTwistedComplex.single C X 0) T)
    (g : closedEven C T (OneSidedTwistedComplex.single C X 0))
    (e : ((Q₀.grading X X).piece 0 ⊓ C.Cycles X X : Submodule K (Q₀.hom X X))),
    composeThrough C X X T f.val g.val = e.val →
      twistedClass _ _ f ≫ twistedClass _ _ g = originalClass X (evenCycleClass C X e))

include hComposition

/-- If the finite suffix equations hold, every even bar evaluation factors through
a realized twisted complex whose summands are copies of `A`. -/
theorem evaluateHomology_factorsThrough_of_suffixEquations (X : O) (unit : Q₀.hom A A)
    (hSuffix : ∀ N, SuffixEquations C A X unit N) (z : HomologyZero C X A X) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      ∃ (i : realize (OneSidedTwistedComplex.single C X 0) ⟶ realize T)
        (p : realize T ⟶ realize (OneSidedTwistedComplex.single C X 0)),
        i ≫ p = originalClass X (evaluateHomology C X A X z) := by
  obtain ⟨N, cycle, hN, rfl⟩ := exists_finite_cycle C X A X z
  obtain ⟨l, b, s, hTri, hDegree, hMC, hg, hEval⟩ := hSuffix N
  obtain ⟨hf, hfg⟩ := hEval cycle hN
  let S := OneSidedTwistedComplex.single C X 0
  let T := suffixTwistedComplex C A X b s unit hTri hDegree hMC
  let f : closedEven C S T := ⟨suffixIncoming C A X b s unit hTri hDegree hMC cycle.val, hf⟩
  let g : closedEven C T S := ⟨suffixOutgoing C A X b s unit hTri hDegree hMC, hg⟩
  have hc := hComposition X T f g (evaluatedEvenCycle C A X cycle) hfg
  rw [evenCycleClass_evaluatedEvenCycle] at hc
  exact ⟨T, fun _ ↦ rfl, twistedClass _ _ f, twistedClass _ _ g, hc⟩

/-- When evaluation of a bar class is the identity, the finite suffix equations
give a retract of a realized twisted complex built from `A`. -/
theorem retract_of_evaluateHomology_eq_id (X : O) (unit : Q₀.hom A A)
    (hSuffix : ∀ N, SuffixEquations C A X unit N) (z : HomologyZero C X A X)
    (hz : originalClass X (evaluateHomology C X A X z) =
      𝟙 (realize (OneSidedTwistedComplex.single C X 0))) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      Nonempty (Retract (realize (OneSidedTwistedComplex.single C X 0)) (realize T)) := by
  obtain ⟨T, hT, i, p, hip⟩ := evaluateHomology_factorsThrough_of_suffixEquations
    C A realize twistedClass originalClass hComposition X unit hSuffix z
  exact ⟨T, hT, ⟨⟨i, p, hip.trans hz⟩⟩⟩

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

/-- The finite suffix equations and the twisted-complex realization imply the
factorization-ideal conclusion for evaluation on the actual two-sided bar homology. -/
theorem evaluateHomology_mem_factorIdeal (X : O) (unit : Q₀.hom A A)
    (hSuffix : ∀ N, SuffixEquations C A X unit N)
    (hEnvelope : ∀ T : C.OneSidedTwistedComplex, T.BuiltFrom A →
      (ObjectProperty.singleton (realize (OneSidedTwistedComplex.single C A 0))).triangEnvelope
        (realize T))
    (z : HomologyZero C X A X) :
    originalClass X (evaluateHomology C X A X z) ∈
      (ObjectProperty.singleton
        (realize (OneSidedTwistedComplex.single C A 0))).triangEnvelope.factorIdeal.hom
        (realize (OneSidedTwistedComplex.single C X 0))
        (realize (OneSidedTwistedComplex.single C X 0)) := by
  obtain ⟨T, hT, i, p, hip⟩ := evaluateHomology_factorsThrough_of_suffixEquations
    C A realize twistedClass originalClass hComposition X unit hSuffix z
  rw [← hip]
  exact ObjectProperty.comp_mem_factorIdeal (hEnvelope T hT) i p

variable [IsTriangulated D] [HasBinaryBiproducts D]
  {Quantum : Type q} {HH : Type h} {HC : Type t}
  [AddCommGroup Quantum] [Module K Quantum] [AddCommGroup HH] [Module K HH]
  [AddCommGroup HC] [Module K HC]

/-- Apply the Cardy criterion with the actual bar homology and the finite suffix equations.
The factorization-ideal premise is obtained from the twisted-complex realization. -/
theorem splitGenerator_of_cardy_of_suffixEquations (unitA : Q₀.hom A A)
    (P : ObjectProperty D) (hP : P.IsClassicalTriangulatedGenerator) (original : D → O)
    (hSuffix : ∀ X, P X → ∀ N, SuffixEquations C A (original X) unitA N)
    (hEnvelope : ∀ T : C.OneSidedTwistedComplex, T.BuiltFrom A →
      (ObjectProperty.singleton (realize (OneSidedTwistedComplex.single C A 0))).triangEnvelope
        (realize T))
    (unit : Quantum) (CO : Quantum →ₗ[K] HC) (OC : HH →ₗ[K] Quantum)
    (quantumPairing : Quantum ≃ₗ[K] Module.Dual K Quantum)
    (hochPairing : HC →ₗ[K] Module.Dual K HH)
    (hCO : Function.Injective CO) (hPair : Set.InjOn hochPairing (Set.range CO))
    (hAdj : ∀ q z, quantumPairing q (OC z) = hochPairing (CO q) z)
    (COZero : ∀ X : D, Quantum →ₗ[K] (X ⟶ X))
    (annulus : ∀ X : D, HH →ₗ[K] HomologyZero C (original X) A (original X))
    (eval : ∀ X : D, HomologyZero C (original X) A (original X) →ₗ[K] (X ⟶ X))
    (hEval : ∀ X : D, P X →
      ∃ e : X ≅ realize (OneSidedTwistedComplex.single C (original X) 0),
        ∀ z, eval X z = e.hom ≫
          originalClass (original X) (evaluateHomology C (original X) A (original X) z) ≫ e.inv)
    (hUnit : ∀ X, P X → COZero X unit = 𝟙 X)
    (hCardy : ∀ X, P X → ∀ z, eval X (annulus X z) = COZero X (OC z)) :
    (ObjectProperty.singleton
      (realize (OneSidedTwistedComplex.single C A 0))).IsClassicalTriangulatedGenerator := by
  apply JainFirst.splitGenerator_of_cardy _ P hP unit CO OC quantumPairing hochPairing
    hCO hPair hAdj (fun X ↦ HomologyZero C (original X) A (original X))
    COZero annulus eval hUnit hCardy
  intro X hX z
  obtain ⟨e, he⟩ := hEval X hX
  obtain ⟨T, hT, i, p, hip⟩ := evaluateHomology_factorsThrough_of_suffixEquations
    C A realize twistedClass originalClass hComposition (original X) unitA (hSuffix X hX) z
  rw [he, ← hip]
  simpa only [Category.assoc] using
    ObjectProperty.comp_mem_factorIdeal (hEnvelope T hT) (e.hom ≫ i) (p ≫ e.inv)

end Realization

end JainFirst.AInfinityCategory.TwoSidedBar
