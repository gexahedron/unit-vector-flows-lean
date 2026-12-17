module

public import JainFirst.CurvedAInfinity
public import JainFirst.RelativeEvaluation
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Weighted Floer operations from rigid counts

For every ordered pair of objects supply a finite type of chords or intersection points with a
parity. For every object path, tuple of its generators `x`, and output `z`, let `c(X; x; z)` be the
coefficient. A path of length zero has one object and an empty input tuple. The associated
operation takes values in the free module on the output generators.

The analytic input consists of the following data and laws.

* Tasks 9–10 supply finite generator types and their parities. For every path, input tuple,
  output and relative class they must justify the finite count of rigid solutions. For each
  fixed path, input tuple and output only finitely many class counts may be nonzero. The index
  theorem must give `|z| = ∑ |xᵢ| + 2 - n` whenever a coefficient at arity `n` is nonzero.
* Task 11 must establish the following identity for every path `X₀,…,Xₙ`, input tuple
  `(x₀,…,xₙ₋₁)` and output `z`. For a block of length `s` starting at `p`, let `X_in` be
  `Xₚ,…,Xₚ₊ₛ`, let `X_out` replace that block by an edge `Xₚ → Xₚ₊ₛ`, and let `y` run over
  the generators for that edge. The sum
  `∑_{s=0}^n ∑_{p=0}^{n-s} ∑_y c(X_in; xₚ,…,xₚ₊ₛ₋₁; y)
    * c(X_out; x₀,…,xₚ₋₁,y,xₚ₊ₛ,…,xₙ₋₁; z)`
  vanishes. In particular `s = 0` inserts the curvature at every vertex, and `n = 0` gives
  `m₁(m₀) = 0`. The class-refined version is an equality in the finite-support additive
  monoid algebra over `ZMod 2`: the coefficient of a class `B` sums over pairs of classes
  `B_in + B_out = B`. The compactified boundary must count exactly these configurations
  modulo two, with the relative class of each broken configuration equal to the indicated sum.
* Choose one common `PolygonClass.evaluate` for all pieces with compatible end normalizations.
  Its additivity specializes each finite class sum to the corresponding sum of weighted counts.
  Task 11 must identify the geometric glued classes with the algebraic sums of these classes.
* Task 12 supplies weighted comparison maps between the curvature-zero complexes, with the
  brane data and relative evaluations transported. For differentials `d` and `d'`, the
  chain-map equations for forward and reverse maps are `F d = d' F` and `G d' = d G`.
  Inverse and concatenation comparisons on cohomology follow from the corresponding chain
  homotopies, for example `G F - id = d h + h d` and `F G - id = d' h' + h' d'`.
* Applying the curvature-zero restriction requires `m₀(X) = 0` on the branes in question.
  For an ordinary cohomology category, supply even cochains `e_X` with `m₁(e_X) = 0`.
  For every closed `f : X ⟶ Y`, the differences `m₂(e_X,f) - f` and `m₂(f,e_Y) - f`
  must lie in the image of `m₁` on that Hom.

The construction works over a commutative coefficient ring of characteristic two. Finite
class-supported counts can be specialized directly to the working field.
-/

@[expose] public noncomputable section

open scoped BigOperators
open TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst

universe u v w

/-- Coefficients of all operations in the bases of the indicated generator modules. -/
structure FloerCountData (R : Type w) (O : Type u) (G : O → O → Type v) where
  /-- The coefficient for a tuple of inputs and one output, including the empty tuple. -/
  coeff (n : ℕ) (X : Fin (n + 1) → O) :
    (∀ i : Fin n, G (X i.castSucc) (X i.succ)) → G (X 0) (X (Fin.last n)) → R

namespace FloerCountData

variable {O : Type u} {G : O → O → Type v}
  {R : Type w} [CommRing R] (c : FloerCountData R O G)

/-- The degrees of the generators supporting an operation satisfy the expected parity equation. -/
def RespectsParity (degree : ∀ X Y, G X Y → ZMod 2) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O) (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ))
    (z : G (X 0) (X (Fin.last n))), c.coeff n X x z ≠ 0 →
      degree _ _ z = (∑ i, degree _ _ (x i)) + (2 - n : ZMod 2)

section FiniteGenerators

variable [∀ X Y, Fintype (G X Y)]

/-- The coefficient of the unsigned quadratic boundary expression for the specified generators. -/
def quadraticCoefficient {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) (z : G (X 0) (X (Fin.last n))) : R :=
  ∑ b : AInfinityBlock n, ∑ y : G (b.innerPath X 0) (b.innerPath X (Fin.last b.length)),
    c.coeff b.length (b.innerPath X) (b.innerTuple X x) y *
      c.coeff b.outerArity (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z)

/-- The coefficient-level compactification and gluing identity in all arities. -/
def BoundaryIdentity : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O) (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ))
    (z : G (X 0) (X (Fin.last n))), c.quadraticCoefficient X x z = 0

end FiniteGenerators

/-- Apply a ring homomorphism to the counts, leaving the generator types fixed. -/
def map {S : Type*} [CommRing S] (φ : R →+* S) : FloerCountData S O G where
  coeff n X x z := φ (c.coeff n X x z)

/-- The parity constraint is preserved by coefficient specialization. -/
theorem respectsParity_map {S : Type*} [CommRing S] (φ : R →+* S)
    {degree : ∀ X Y, G X Y → ZMod 2} (h : c.RespectsParity degree) :
    (c.map φ).RespectsParity degree :=
  fun n X x z hz ↦ h n X x z fun e ↦ hz (by simp [map, e])

/-- The quadratic identity is preserved by coefficient specialization. -/
theorem boundaryIdentity_map [∀ X Y, Fintype (G X Y)] {S : Type*} [CommRing S]
    (φ : R →+* S) (h : c.BoundaryIdentity) : (c.map φ).BoundaryIdentity := by
  intro n X x z
  simpa only [quadraticCoefficient, map, map_sum, map_mul, map_zero] using
    congrArg φ (h n X x z)

/-- The grading of a free module whose basis vectors are assigned parities. -/
def freeGrading {I : Type v} (R : Type w) [CommRing R] (degree : I → ZMod 2) :
    InternalGrading R (I →₀ R) (ZMod 2) where
  piece p := Finsupp.supported R R {i | degree i = p}
  isInternal := by
    classical
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · intro p
      refine (Finsupp.disjoint_supported_supported (M := R) (R := R)
        (s := {i | degree i = p}) (t := {i | degree i ≠ p})
        (Set.disjoint_left.mpr fun _ hi hni ↦ hni hi)).mono_right ?_
      refine iSup_le fun q ↦ iSup_le fun hqp ↦ Finsupp.supported_mono ?_
      intro i hi hip
      exact hqp (hi.symm.trans hip)
    · rw [← Finsupp.supported_iUnion, show (⋃ p : ZMod 2, {i | degree i = p}) = Set.univ by
        ext i
        simp, Finsupp.supported_univ]

/-- The free cochain quiver with the indicated basis grading. -/
def cochainQuiver (degree : ∀ X Y, G X Y → ZMod 2) : ParityLinearQuiver R O :=
  ParityLinearQuiver.ofHom (fun X Y ↦ ModuleCat.of R (G X Y →₀ R))
    (fun X Y ↦ freeGrading R (degree X Y))

variable [∀ X Y, Fintype (G X Y)]

/-- The output vector of the operation on the indicated tuple of generators. -/
def generatorValue {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) :
    G (X 0) (X (Fin.last n)) →₀ R :=
  ∑ z : G (X 0) (X (Fin.last n)), c.coeff n X x z • Finsupp.single z 1

/-- The coordinates of the output on generators are the supplied counts. -/
@[simp]
theorem generatorValue_apply {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) (z : G (X 0) (X (Fin.last n))) :
    c.generatorValue X x z = c.coeff n X x z := by
  classical
  simp [generatorValue, Finset.sum_apply', Finsupp.single_apply]

/-- The unique multilinear extension of the counts to cochains. -/
def operations (degree : ∀ X Y, G X Y → ZMod 2) : (cochainQuiver (R := R) degree).Operations :=
  fun n X ↦
    ∑ x : (∀ i : Fin n, G (X i.castSucc) (X i.succ)),
      ((LinearMap.id : R →ₗ[R] R).smulRight (c.generatorValue X x)).compMultilinearMap
        ((MultilinearMap.mkPiRing R (Fin n) 1).compLinearMap fun i ↦ Finsupp.lapply (x i))

/-- Expand the operation on arbitrary cochains as a finite sum over tuples of generators. -/
theorem operations_apply (degree : ∀ X Y, G X Y → ZMod 2) {n : ℕ}
    (X : Fin (n + 1) → O) (a : ∀ i : Fin n, G (X i.castSucc) (X i.succ) →₀ R) :
    c.operations degree n X a =
      ∑ x : (∀ i : Fin n, G (X i.castSucc) (X i.succ)),
        (∏ i, a i (x i)) • c.generatorValue X x := by
  rw [operations, sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change ((∏ i, a i (x i)) * 1) • c.generatorValue X x = _
  rw [mul_one]

/-- The operations agree with the supplied counts on tuples of generators. -/
@[simp]
theorem operations_on_generators (degree : ∀ X Y, G X Y → ZMod 2) {n : ℕ}
    (X : Fin (n + 1) → O) (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) :
    c.operations degree n X (fun i ↦ Finsupp.single (x i) 1) = c.generatorValue X x := by
  classical
  rw [operations_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_smul]
  · simp

/-- The extension of a parity-compatible coefficient family has operations of degree `2 - n`. -/
theorem operations_respectsGrading {degree : ∀ X Y, G X Y → ZMod 2}
    (h : c.RespectsParity degree) : (c.operations degree).RespectsGrading := by
  classical
  intro n X d a ha
  change (∀ i : Fin n, G (X i.castSucc) (X i.succ) →₀ R) at a
  change ∀ i, a i ∈ Finsupp.supported R R
    {g | degree (X i.castSucc) (X i.succ) g = d i} at ha
  rw [operations_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  by_cases hx : (∏ i, a i (x i)) = 0
  · simp [hx]
  refine Submodule.smul_mem _ _ ?_
  rw [show ((cochainQuiver (R := R) degree).grading (X 0) (X (Fin.last n))).piece
      ((∑ i, d i) + (2 - n : ZMod 2)) = Finsupp.supported R R
        {z | degree _ _ z = (∑ i, d i) + (2 - n : ZMod 2)} by rfl, Finsupp.mem_supported]
  intro z hz
  have hx' (i : Fin n) : a i (x i) ≠ 0 := fun hi ↦
    hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hd (i : Fin n) : degree _ _ (x i) = d i :=
    ((Finsupp.mem_supported R (a i)).mp (ha i)) (Finsupp.mem_support_iff.mpr (hx' i))
  simpa only [Set.mem_ofPred_eq, hd] using
    h n X x z (by simpa using Finsupp.mem_support_iff.mp hz)

private theorem extend_on_generators (degree : ∀ X Y, G X Y → ZMod 2) {n : ℕ}
    (X : Fin (n + 1) → O) (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) :
    let Q := cochainQuiver (R := R) degree
    (c.operations degree).extend X (fun i ↦ Q.ι _ _ (Finsupp.single (x i) 1)) =
      Q.ι (X 0) (X (Fin.last n)) (c.generatorValue X x) := by
  dsimp only
  rw [ParityLinearQuiver.Operations.extend_included, c.operations_on_generators]

private theorem insertion_on_generators (degree : ∀ X Y, G X Y → ZMod 2) {n : ℕ}
    (X : Fin (n + 1) → O) (b : AInfinityBlock n)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) :
    let Q := cochainQuiver (R := R) degree
    let m := c.operations degree
    m.insertion X b (fun i ↦ Q.ι _ _ (Finsupp.single (x i) 1)) =
      Q.ι (X 0) (X (Fin.last n))
        (∑ y : G (b.innerPath X 0) (b.innerPath X (Fin.last b.length)),
          ∑ z : G (X 0) (X (Fin.last n)),
            (c.coeff b.length (b.innerPath X) (b.innerTuple X x) y *
              c.coeff b.outerArity (b.outerPath X) (b.replaceTuple X x y)
                (b.outerOutput X z)) • Finsupp.single z 1) := by
  classical
  dsimp only
  let Q := cochainQuiver (R := R) degree
  let m := c.operations degree
  let inc (S T : O) (a : G S T) : Q.ambient := Q.ι S T (Finsupp.single a 1)
  let a : Fin n → Q.ambient := fun i ↦ inc _ _ (x i)
  change m.insertion X b a = _
  rw [m.insertion_apply, ← m.outerLinear_apply, ← b.map_innerTuple X inc x]
  have hi := extend_on_generators c degree (b.innerPath X) (b.innerTuple X x)
  change m.extend (b.innerPath X) (fun i ↦ inc _ _ (b.innerTuple X x i)) = _ at hi
  rw [hi, generatorValue]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [m.outerLinear_apply]
  change c.coeff b.length (b.innerPath X) (b.innerTuple X x) y •
    m.extend (b.outerPath X) (b.replaceInputs a (inc _ _ y)) = _
  rw [← b.map_replaceTuple X inc x y]
  have ho := extend_on_generators c degree (b.outerPath X) (b.replaceTuple X x y)
  change m.extend (b.outerPath X) (fun i ↦ inc _ _ (b.replaceTuple X x y i)) = _ at ho
  rw [ho, generatorValue]
  simp only [map_sum, Finset.smul_sum, map_smul]
  let e : G (X 0) (X (Fin.last n)) ≃
      G (b.outerPath X 0) (b.outerPath X (Fin.last b.outerArity)) :=
    Equiv.cast (congrArg (fun p : O × O ↦ G p.1 p.2) (b.outer_endpoints X).symm)
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have he : e z = b.outerOutput X z := by
    simp [e, Equiv.cast_apply, AInfinityBlock.outerOutput]
  rw [he, mul_smul]
  let r := c.coeff b.length (b.innerPath X) (b.innerTuple X x) y
  let s := c.coeff b.outerArity (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z)
  change r • (s • inc _ _ (b.outerOutput X z)) = r • (s • inc _ _ z)
  rw [b.map_outerOutput X inc z]

/-- On the generators, the Stasheff expression is exactly the vector of boundary coefficients. -/
theorem stasheff_on_generators (degree : ∀ X Y, G X Y → ZMod 2) {n : ℕ}
    (X : Fin (n + 1) → O) (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) :
    (c.operations degree).stasheff X (fun i ↦ Finsupp.single (x i) 1) =
      (cochainQuiver (R := R) degree).ι (X 0) (X (Fin.last n))
        (∑ z : G (X 0) (X (Fin.last n)),
          c.quadraticCoefficient X x z • Finsupp.single z 1) := by
  classical
  rw [ParityLinearQuiver.Operations.stasheff_apply]
  simp only [insertion_on_generators, ← map_sum]
  congr 1
  simp only [quadraticCoefficient, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact Finset.sum_comm

/-- The coefficient identities imply the Stasheff identities on arbitrary cochains. -/
theorem operations_stasheff {degree : ∀ X Y, G X Y → ZMod 2}
    (h : c.BoundaryIdentity) (n : ℕ) (X : Fin (n + 1) → O) :
    (c.operations degree).stasheff X = 0 := by
  classical
  apply Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne)
  intro x
  simp only [Finsupp.coe_basisSingleOne, zero_apply]
  exact (c.stasheff_on_generators degree X x).trans (by simp [h n X x])

/-- Finite counts satisfying the parity and quadratic boundary identities give a curved A∞
category whose Hom modules are the free modules on the specified generators. -/
def toCurvedAInfinityCategory [CharP R 2] (degree : ∀ X Y, G X Y → ZMod 2)
    (hdegree : c.RespectsParity degree) (hboundary : c.BoundaryIdentity) :
    CurvedAInfinityCategory (cochainQuiver (R := R) degree) where
  m := c.operations degree
  respectsGrading := c.operations_respectsGrading hdegree
  stasheff := c.operations_stasheff hboundary

section Weights

variable {K : Type*} [Field K] [CharP K 2] {Λ : Type*} [AddCommMonoid Λ]

/-- Specialize a finite class-supported mod-two sum by an additive evaluation in the unit group. -/
def weightSpecialization (w : Λ →+ Additive Kˣ) : AddMonoidAlgebra (ZMod 2) Λ →+* K :=
  AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (dvd_refl 2) K)
    ((Units.coeHom K).comp w.toMultiplicativeLeft) fun _ _ ↦ mul_comm _ _

/-- The weight of one relative class with its mod-two coefficient. -/
@[simp]
theorem weightSpecialization_single (w : Λ →+ Additive Kˣ) (B : Λ) (a : ZMod 2) :
    weightSpecialization w (AddMonoidAlgebra.single B a) =
      ZMod.castHom (dvd_refl 2) K a * (↑(Additive.toMul (w B) : Kˣ) : K) := by
  simp [weightSpecialization]

/-- Specialization is the finite sum of mod-two counts times their relative weights. -/
theorem weightSpecialization_apply (w : Λ →+ Additive Kˣ)
    (a : AddMonoidAlgebra (ZMod 2) Λ) :
    weightSpecialization w a =
      a.coeff.sum (fun B c ↦
        ZMod.castHom (dvd_refl 2) K c * (↑(Additive.toMul (w B) : Kˣ) : K)) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a]
  simp only [map_finsuppSum, weightSpecialization_single]

open Classical in
/-- The coefficient of a class in the boundary expression sums over all class splittings. -/
theorem class_quadraticCoefficient_apply
    (counts : FloerCountData (AddMonoidAlgebra (ZMod 2) Λ) O G)
    {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ)) (z : G (X 0) (X (Fin.last n))) (B : Λ) :
    (counts.quadraticCoefficient X x z).coeff B =
      ∑ b : AInfinityBlock n, ∑ y : G (b.innerPath X 0) (b.innerPath X (Fin.last b.length)),
        (counts.coeff b.length (b.innerPath X) (b.innerTuple X x) y).coeff.sum fun U a ↦
          (counts.coeff b.outerArity (b.outerPath X) (b.replaceTuple X x y)
            (b.outerOutput X z)).coeff.sum fun V c ↦ if U + V = B then a * c else 0 := by
  simp only [quadraticCoefficient, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    AddMonoidAlgebra.coeff_mul]

/-- The class-refined boundary identity can be verified one class at a time. -/
theorem classBoundaryIdentity_iff (counts : FloerCountData (AddMonoidAlgebra (ZMod 2) Λ) O G) :
    counts.BoundaryIdentity ↔
      ∀ (n : ℕ) (X : Fin (n + 1) → O) (x : ∀ i : Fin n, G (X i.castSucc) (X i.succ))
        (z : G (X 0) (X (Fin.last n))) (B : Λ),
        (counts.quadraticCoefficient X x z).coeff B = 0 := by
  constructor
  · intro h n X x z B
    simp [h n X x z]
  · intro h n X x z
    apply AddMonoidAlgebra.coeff_injective
    ext B
    exact h n X x z B

/-- Class-refined mod-two counts satisfying parity and the convolution boundary identities
give the weighted curved A∞ category after specialization. -/
def weightedCategory (counts : FloerCountData (AddMonoidAlgebra (ZMod 2) Λ) O G)
    (w : Λ →+ Additive Kˣ) (degree : ∀ X Y, G X Y → ZMod 2)
    (hdegree : counts.RespectsParity degree) (hboundary : counts.BoundaryIdentity) :
    CurvedAInfinityCategory (cochainQuiver (R := K) degree) :=
  (counts.map (weightSpecialization w)).toCurvedAInfinityCategory degree
    (counts.respectsParity_map _ hdegree) (counts.boundaryIdentity_map _ hboundary)

end Weights
end FloerCountData

namespace PolygonClass

open AlgebraicTopology

/-- The coefficient specialization for the common polygon evaluation supplied by the branes. -/
def weightSpecialization {K : Type} [Field K] [CharP K 2] {ι : Type} {X : TopCat.{0}}
    (L : ι → Set X) {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) X}
    (β : ∀ j, BackgroundBrane (TopPair.ofSubset (L j)) (ModuleCat.of ℤ (Additive Kˣ)) χ) :
    AddMonoidAlgebra (ZMod 2) (PolygonClass X L) →+* K :=
  FloerCountData.weightSpecialization (PolygonClass.evaluate L β).toAddMonoidHom

end PolygonClass
end JainFirst
