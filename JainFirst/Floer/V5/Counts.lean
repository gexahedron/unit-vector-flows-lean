module

public import JainFirst.Floer.V5.Geometry
public import JainFirst.Floer.V4.Nonbypass
public import JainFirst.BarCohomologicalGeneration
public import JainFirst.Floer.V4.Cards.AlgebraUnits
import all JainFirst.Floer.V3.CountFunctor
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.FloerCountData

/-!
# Hybrid counts and the same intrinsic algebraic spine

The source operations, mixed matrices and every mirror component below use one count
family. A count presentation contains types and class-reading maps only. Its realization
by native treed discs is a separate open premise; a presentation alone is not geometry.
Only positive fibres are counted. Actual disc potentials are separate from this convention.

Strict original units allow the existing bar criterion to supply intrinsic generation.
The extension and completed comparison are proved consequences, rather than root inputs.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- Integral classes retain the four decorations, including both torus local systems. -/
abbrev HybridClass := PolygonClass (TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g)

/-- Types and class readings for the proposed positive rigid moduli, with no theorem fields. -/
structure CountPresentation where
  /-- The proposed unparametrized rigid fibre. -/
  rigid : ∀ (n : ℕ) (X : Fin (n + 2) → Option V2.Label),
    (∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ)) →
      D.Generators (X 0) (X (Fin.last (n + 1))) → Type
  /-- Read the integral class before any coefficient specialization. -/
  relClass : ∀ n X x z, rigid n X x z → HybridClass (G := G) (g := g)

/-- Finiteness is an explicitly bound hypothesis, not a field of the presentation. -/
def RigidFiniteness (P : CountPresentation D) : Prop :=
  ∀ n X x z, Finite (P.rigid n X x z)

variable (P : CountPresentation D) (fR : RigidFiniteness D P)

/-- Positive class counts with nullary coefficient zero, without nullary finiteness. -/
def classCounts : FloerCountData (AddMonoidAlgebra (ZMod 2)
    (HybridClass (G := G) (g := g))) (Option V2.Label) D.Generators where
  coeff
    | 0, _, _, _ => 0
    | n + 1, X, x, z =>
      letI := fR n X x z
      modTwoClassCount (P.relClass n X x z)

/-- The source uses the literal `some` restriction of this same count family. -/
abbrev sourceQuiver := FloerCountData.cochainQuiver (R := K)
  (fun X Y ↦ D.degree (some X) (some Y))

/-- Weight specialization also works over the completed coefficient ring. -/
def ringCounts {R : Type} [CommRing R] [CharP R 2]
    (w : HybridClass (G := G) (g := g) →+ Additive Rˣ) :=
  (classCounts D P fR).map (V3.ringWeightSpecialization w)

/-- The source coefficient is the actual restricted, weighted hybrid count. -/
def sourceCounts (w : HybridClass (G := G) (g := g) →+ Additive Kˣ) :
    FloerCountData K V2.Label (fun X Y ↦ D.Generators (some X) (some Y)) where
  coeff n X x z := (ringCounts D P fR w).coeff n (some ∘ X) x z

/-- The positive coefficients have the geometric mod-two grading. -/
def CountParity : Prop := (classCounts D P fR).RespectsParity D.degree

/-- The hybrid boundary theorem after the stationary bubble terms have been cancelled. -/
def SourceBoundary (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    [∀ X Y, Fintype (D.Generators X Y)] : Prop :=
  (sourceCounts D P fR w).BoundaryIdentity

/-- Restriction and specialization preserve parity. -/
theorem sourceParity (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (h : CountParity D P fR) :
    (sourceCounts D P fR w).RespectsParity (fun X Y ↦ D.degree (some X) (some Y)) :=
  fun n X x z hz ↦ (classCounts D P fR).respectsParity_map
    (V3.ringWeightSpecialization w) h n (some ∘ X) x z hz

variable [∀ X Y, Fintype (D.Generators X Y)]

/-- The actual source category; no independent operations or realization category are chosen. -/
def sourceCategory (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (hdegree : CountParity D P fR) (hboundary : SourceBoundary D P fR w) :
    AInfinityCategory (sourceQuiver D) where
  toCurvedAInfinityCategory := (sourceCounts D P fR w).toCurvedAInfinityCategory _
    (sourceParity D P fR w hdegree) hboundary
  curvature_zero X := by
    classical
    change (sourceCounts D P fR w).operations _ 0 ![X] (fun i ↦ i.elim0) = 0
    rw [FloerCountData.operations_apply]
    have hz (x : ∀ i : Fin 0,
        D.Generators (some ((![X]) i.castSucc)) (some ((![X]) i.succ))) :
        (sourceCounts D P fR w).generatorValue ![X] x = 0 := by
      ext z
      rw [FloerCountData.generatorValue_apply]
      exact map_zero _
    simp only [hz, smul_zero, Finset.sum_const_zero]

variable {R : Type} [CommRing R] [CharP R 2]
  (wR : HybridClass (G := G) (g := g) →+ Additive Rˣ)

/-- One homogeneous part of the mixed Morse/intersection basis. -/
abbrev MixedGenerator (X : V2.Label) (p : ZMod 2) :=
  {x : D.Generators none (some X) // D.degree none (some X) x = p}

/-- The unary coefficient is fixed by the native count presentation. -/
def mixedUnaryCoefficient (X : V2.Label) (x z : D.Generators none (some X)) : R :=
  (ringCounts D P fR wR).coeff 1 ![none, some X]
    (Fin.snoc (α := fun i : Fin 1 ↦ D.Generators ((![none, some X]) i.castSucc)
      ((![none, some X]) i.succ)) (fun i ↦ i.elim0) x) z

/-- The mixed differential has the actual homogeneous generator basis. -/
def mixedDifferential (X : V2.Label) (p q : ZMod 2) :
    (MixedGenerator D X p →₀ R) →ₗ[R] (MixedGenerator D X q →₀ R) := by
  classical
  exact Finsupp.linearCombination R fun x ↦ ∑ z : MixedGenerator D X q,
    mixedUnaryCoefficient D P fR wR X x.val z.val • Finsupp.single z 1

/-- Oh's bubble-corrected scalar-square equation, stated for the actual mixed matrices. -/
def MixedScalarSquare (X : V2.Label) (potential : R) : Prop :=
  (mixedDifferential D P fR wR X 1 0).comp (mixedDifferential D P fR wR X 0 1) =
      potential • LinearMap.id ∧
    (mixedDifferential D P fR wR X 0 1).comp (mixedDifferential D P fR wR X 1 0) =
      potential • LinearMap.id

/-- The same finite-free matrix-factorization construction as V3, on the hybrid basis. -/
def mixedFactorization (X : V2.Label) (potential : R)
    (hsquare : MixedScalarSquare D P fR wR X potential) :
    TauCeti.MatrixFactorization R potential :=
  ⟨{ X₀ := FGModuleCat.of R (MixedGenerator D X 0 →₀ R)
     X₁ := FGModuleCat.of R (MixedGenerator D X 1 →₀ R)
     d₀ := FGModuleCat.ofHom (mixedDifferential D P fR wR X 0 1)
     d₁ := FGModuleCat.ofHom (mixedDifferential D P fR wR X 1 0)
     d₀_comp_d₁ := by apply FGModuleCat.hom_ext; exact hsquare.1
     d₁_comp_d₀ := by apply FGModuleCat.hom_ext; exact hsquare.2 },
    inferInstance, inferInstance⟩

variable [Algebra K R] (potential : R)
  (hsquare : ∀ X, MixedScalarSquare D P fR wR X potential)

/-- Every target object is pinned to this datum's mixed differential. -/
abbrev ownMixedObjects (X : V2.Label) := mixedFactorization D P fR wR X potential (hsquare X)

/-- Transport object equalities only, retaining the actual positive functor component. -/
def ownCountCochain (C : AInfinityCategory (sourceQuiver D))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X)
    {n : ℕ} (X : Fin (n + 1) → V2.Label)
    (x : ∀ i : Fin n, D.Generators (some (X i.castSucc)) (some (X i.succ))) :
    CurvedDuplexDG.Cochains MatrixFactorization.toModuleDuplex
      (ownMixedObjects D P fR wR potential hsquare (X 0))
      (ownMixedObjects D P fR wR potential hsquare (X (Fin.last n))) := by
  have v := F.component n X (fun i ↦ Finsupp.single (x i) 1)
  rw [hobj (X 0), hobj (X (Fin.last n))] at v
  exact v

/-- The next-arity count with the universal mixed input prepended. -/
def mixedPolygonCoefficient {n : ℕ} (X : Fin (n + 1) → V2.Label)
    (x : ∀ i : Fin n, D.Generators (some (X i.castSucc)) (some (X i.succ)))
    (a : D.Generators none (some (X 0)))
    (z : D.Generators none (some (X (Fin.last n)))) : R :=
  (ringCounts D P fR wR).coeff (n + 1) (Fin.cons none (some ∘ X)) (Fin.cons a x) z

/-- Every matrix entry in all four parity blocks is an actual hybrid polygon count. -/
def OwnCountComponents (C : AInfinityCategory (sourceQuiver D))
    (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K)
      (w := potential)).toAInfinity)
    (hobj : ∀ X, F.obj X = ownMixedObjects D P fR wR potential hsquare X) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → V2.Label)
    (x : ∀ i : Fin n, D.Generators (some (X i.castSucc)) (some (X i.succ))),
    let c := ownCountCochain D P fR wR potential hsquare C F hobj X x
    (∀ (a : MixedGenerator D (X 0) 0) (z : MixedGenerator D (X (Fin.last n)) 0),
      (show MixedGenerator D (X (Fin.last n)) 0 →₀ R from
        c.1.1.hom (Finsupp.single a 1)) z =
        mixedPolygonCoefficient D P fR wR X x a.val z.val) ∧
    (∀ (a : MixedGenerator D (X 0) 1) (z : MixedGenerator D (X (Fin.last n)) 1),
      (show MixedGenerator D (X (Fin.last n)) 1 →₀ R from
        c.1.2.hom (Finsupp.single a 1)) z =
        mixedPolygonCoefficient D P fR wR X x a.val z.val) ∧
    (∀ (a : MixedGenerator D (X 0) 0) (z : MixedGenerator D (X (Fin.last n)) 1),
      (show MixedGenerator D (X (Fin.last n)) 1 →₀ R from
        c.2.1.hom (Finsupp.single a 1)) z =
        mixedPolygonCoefficient D P fR wR X x a.val z.val) ∧
    (∀ (a : MixedGenerator D (X 0) 1) (z : MixedGenerator D (X (Fin.last n)) 0),
      (show MixedGenerator D (X (Fin.last n)) 0 →₀ R from
        c.2.2.hom (Finsupp.single a 1)) z =
        mixedPolygonCoefficient D P fR wR X x a.val z.val)

/-- The positive mixed Stasheff identity contains no extra vanishing curvature insertion. -/
def MixedPositiveStasheff : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → V2.Label)
    (a : D.Generators none (some (X 0)) →₀ R)
    (x : ∀ i : Fin (n + 1), D.Generators (some (X i.castSucc)) (some (X i.succ)) →₀ R),
    let Q := FloerCountData.cochainQuiver (R := R) D.degree
    let m := (ringCounts D P fR wR).operations D.degree
    m.positiveStasheff (Fin.cons none (some ∘ X))
      (Fin.cons (Q.ι none (some (X 0)) a)
        (fun i ↦ Q.ι (some (X i.castSucc)) (some (X i.succ)) (x i))) = 0

/-- Nonzero source cohomology forces a literal Morse or intersection generator. -/
theorem nonempty_generators_of_nontrivial
    (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
    (hdegree : CountParity D P fR) (hboundary : SourceBoundary D P fR w)
    (X Y : V2.Label)
    (h : Nontrivial ((sourceCategory D P fR w hdegree hboundary).HomCohomology X Y)) :
    Nonempty (D.Generators (some X) (some Y)) := by
  by_contra hn
  let : IsEmpty (D.Generators (some X) (some Y)) := ⟨fun x ↦ hn ⟨x⟩⟩
  let C := sourceCategory D P fR w hdegree hboundary
  have hFree : Subsingleton (D.Generators (some X) (some Y) →₀ K) := inferInstance
  have hCycles : Subsingleton (C.Cycles X Y) :=
    ⟨fun a b ↦ Subtype.ext (@Subsingleton.elim _ hFree a.val b.val)⟩
  let := hCycles
  exact (not_subsingleton_iff_nontrivial.mpr h)
    ((C.cohomologyClass_surjective X Y).subsingleton)

end JainFirst.Floer.V5

namespace JainFirst.Floer.V5

universe u v u' v' w

/-- Strict units and the bar unit-in-image premise discharge the entire V4 extension.
The bar and functor hypotheses remain explicit; no generation theorem is assumed. -/
theorem exactCountExtension_of_strictUnits_and_bar
    {k : Type w} [Field k] [CharP k 2] {O : Type u} {O' : Type u'}
    {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}
    (C : AInfinityCategory Q) (B : AInfinityCategory Q') (F : C.ParityFunctor B)
    (U : C.StrictUnits) (W : B.StrictUnits) (T : O)
    [∀ X, Module.Finite k (Q.hom T X)]
    (hF : F.IsCohomologicallyUnital U.toCohomologicalUnits W.toCohomologicalUnits)
    (hbar : ∀ X, U.toCohomologicalUnits.unitClass X ∈
      Set.range (TwoSidedBar.evaluateHomology C X T X)) :
    V4.ExactCountExtension C B F T := by
  apply (V4.exactCountExtension_iff C B F T).mpr
  apply V3.exactCountExtension'_of_strictUnits C B F U W T hF
  exact V3.torusSplitGenerates_of_unit_mem_image_of_strictUnits C
    U.toCohomologicalUnits (twistedUnits C U) U T hbar

end JainFirst.Floer.V5
