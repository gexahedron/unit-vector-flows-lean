module

public import JainFirst.TorusRetractCorners
public import JainFirst.LaurentProjectionTheorem
public import JainFirst.TorusRestriction
public import JainFirst.MatrixFactorizationDG
import all JainFirst.BarCohomologyRealization
import all JainFirst.BarCohomologicalRealization
import all JainFirst.TorusSplitGenerationTransfer

/-! # One-object matrix comparisons on retracts of torus twists -/

public noncomputable section
open CategoryTheory TauCeti
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
open JainFirst.Floer.V3 JainFirst.LaurentCorners

namespace JainFirst
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

section General
universe u v
variable {k : Type} {O : Type u} {O' : Type v} [Field k] [CharP k 2] {Q : ParityLinearQuiver k O}
  {Q' : ParityLinearQuiver k O'} (C : AInfinityCategory Q) (D : AInfinityCategory Q')

/-- Total Hom comparison for a pair of finite twists, with the multiplication needed for corners. -/
structure PairHomComparison (X : Bool → O) (Y : Bool → O') where
  equiv : ∀ i j, C.HomCohomology (X i) (X j) ≃ₗ[k] D.HomCohomology (Y i) (Y j)
  comp : ∀ i j l a b, equiv i l (C.cohomologyComp _ _ _ a b) =
    D.cohomologyComp _ _ _ (equiv i j a) (equiv j l b)

/-- Finite curved matrices presenting the four total Hom groups of a chosen pair.
Closed matrices represent all classes, and multiplication computes composition. -/
structure FiniteMatrixPresentation (X : Bool → O) {R : Type} [CommRing R] (w : R) where
  rank : Bool → ℕ
  d : ∀ i, Mat (rank i) (rank i) R
  curvature : ∀ i, d i * d i = w • 1
  read : ∀ i j (x : Mat (rank j) (rank i) R), Closed (d j) (d i) x → C.HomCohomology (X i) (X j)
  onto : ∀ i j c, ∃ x hx, read i j x hx = c
  equal : ∀ i j x y hx hy, read i j x hx = read i j y hy ↔ Homologous (d j) (d i) x y
  zero : ∀ i j x hx, read i j x hx = 0 ↔ Boundary (d j) (d i) x
  product : ∀ i j l x y hx hy hxy, read i l (y*x) hxy =
    C.cohomologyComp _ _ _ (read i j x hx) (read j l y hy)

variable {C D}

/-- A nonzero matrix corner for the presented differentials gives a nonzero cohomological corner. -/
theorem FiniteMatrixPresentation.exists_corner_of {R : Type} [CommRing R] [CharP R 2]
    {X : Bool → O} {w : R} (M : FiniteMatrixPresentation C X w)
    (corner : ∀ {e f}, Projection (M.d false) e → Projection (M.d true) f →
      ¬ Boundary (M.d false) (M.d false) e → ¬ Boundary (M.d true) (M.d true) f →
      ¬ VanishingCorner (a := M.d false) (b := M.d true) e f)
    (p : ∀ i, C.HomCohomology (X i) (X i))
    (hn : ∀ i, p i ≠ 0) (hi : ∀ i, C.cohomologyComp _ _ _ (p i) (p i) = p i) :
    ∃ c, C.cornerMap (p false) (p true) c ≠ 0 := by
  choose e ce rep using fun i => M.onto i i (p i)
  have proj i : Projection (M.d i) (e i) := by
    refine ⟨ce i, (M.equal i i _ _ (closed_mul (ce i) (ce i)) (ce i)).mp ?_⟩
    rw [M.product i i i _ _ (ce i) (ce i), rep, hi]
  have nz i : ¬ Boundary (M.d i) (M.d i) (e i) := by
    intro h; exact hn i ((rep i).symm.trans ((M.zero _ _ _ _).mpr h))
  have mixed := corner (proj false) (proj true) (nz false) (nz true)
  by_contra! h
  apply mixed
  intro x hx
  have hc := closed_mul (ce true) (closed_mul hx (ce false))
  rw [Matrix.mul_assoc]
  apply (M.zero false true _ hc).mp
  rw [M.product false true true _ _ (closed_mul hx (ce false)) (ce true),
    M.product false false true _ _ (ce false) hx, rep, rep]
  exact h (M.read false true x hx)

/-- Nonzero idempotents in a matrix presentation have a nonzero mixed corner. -/
theorem FiniteMatrixPresentation.exists_corner {ι : Type} [Fintype ι] (roots : ι → kˣ) {q : ι → k}
    (hr : ∀ i, (roots i : k)^2 = q i) {X : Bool → O}
    (M : FiniteMatrixPresentation C X (EquatorJacobian.laurentPotential q))
    (p : ∀ i, C.HomCohomology (X i) (X i))
    (hn : ∀ i, p i ≠ 0) (hi : ∀ i, C.cohomologyComp _ _ _ (p i) (p i) = p i) :
    ∃ c, C.cornerMap (p false) (p true) c ≠ 0 := by
  exact M.exists_corner_of (laurentCorner roots hr (M.curvature false) (M.curvature true)) p hn hi

theorem PairHomComparison.pull_corner {X : Bool → O} {Y : Bool → O'}
    (E : PairHomComparison C D X Y) (p : ∀ i, C.HomCohomology (X i) (X i))
    (h : ∃ c, D.cornerMap (E.equiv false false (p false)) (E.equiv true true (p true)) c ≠ 0) :
    ∃ c, C.cornerMap (p false) (p true) c ≠ 0 := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨x,rfl⟩ := (E.equiv false true).surjective z
  refine ⟨x, fun hx => hz ?_⟩
  have he := congrArg (E.equiv false true) hx
  change E.equiv false true (C.cohomologyComp _ _ _ (C.cohomologyComp _ _ _ _ x) _) = _ at he
  rwa [E.comp false true true, E.comp false false true, map_zero] at he

/-- The nonzero idempotents on this particular pair have a nonzero joint image. -/
abbrev HasMixedCorners (C : AInfinityCategory Q) (X : Bool → O) : Prop :=
  ∀ p : ∀ i, C.HomCohomology (X i) (X i), (∀ i, p i ≠ 0) →
    (∀ i, C.cohomologyComp _ _ _ (p i) (p i) = p i) →
    ∃ c, C.cornerMap (p false) (p true) c ≠ 0

theorem PairHomComparison.descend {X : Bool → O} {Y : Bool → O'}
    (E : PairHomComparison C D X Y) (h : HasMixedCorners D Y) : HasMixedCorners C X := by
  intro p hn hi
  apply E.pull_corner p
  apply h (fun i => E.equiv i i (p i))
  · exact fun i hz => hn i ((E.equiv i i).map_eq_zero_iff.mp hz)
  · intro i
    rw [← E.comp, hi]

private def functorPairComparison (F : C.ParityFunctor D)
    (hF : ∀ x y, Function.Bijective (F.cohomologyMap x y)) (X : Bool → O) :
    PairHomComparison C D X (F.obj ∘ X) where
  equiv i j := LinearEquiv.ofBijective _ (hF (X i) (X j))
  comp _ _ _ a b := F.cohomologyMap_comp a b

end General

variable {k O : Type} [Field k] [CharP k 2] {Q : ParityLinearQuiver.{0,0,0} k O}
  (C : AInfinityCategory Q) (T : O) {ι : Type} [Fintype ι] (q : ι → k)
  {R : Type} [CommRing R] [Algebra k R] [CharP R 2] (w : R)
local notation "CT" => torusRestriction C T
local notation "W" => EquatorJacobian.laurentPotential q
local notation "MF" => (MatrixFactorization.dgCategoryOver (K := k) (w := w)).toAInfinity

/-- Relabelling the two finite torus twists and reading their totalized matrices. -/
def TorusTwistPresentation (F : (CT).ParityFunctor MF) : Prop :=
  ∀ (X : Bool → C.OneSidedTwistedComplex), (∀ i, (X i).BuiltFrom T) →
    ∃ (Y : Bool → (CT).OneSidedTwistedComplex),
      Nonempty (PairHomComparison (twistedCategory C) (twistedCategory CT) X Y) ∧
      Nonempty (FiniteMatrixPresentation (twistedCategory MF)
        (fun i => (twistedFunctor CT MF F).obj (Y i)) w)

/-- A one-object comparison and finite matrix totalization over the chosen coefficient ring. -/
def OneObjectMatrixModel : Prop :=
  ∃ (F : (CT).ParityFunctor MF), Function.Bijective (F.cohomologyMap () ()) ∧
    TorusTwistPresentation C T w F

/-- The Laurent specialization of the one-object comparison. -/
abbrev LaurentTorusModel := OneObjectMatrixModel C T W

set_option allowUnsafeReducibility true in
attribute [local reducible] instCategoryCohomologyCategory instPreadditiveCohomologyCategory
attribute [local irreducible] twistedCategory

theorem matrixModel_corners
    (corner : ∀ {m n} {a e : Mat m m R} {b f : Mat n n R}, a*a = w • 1 → b*b = w • 1 →
      Projection a e → Projection b f → ¬ Boundary a a e → ¬ Boundary b b f →
      ¬ VanishingCorner (a := a) (b := b) e f)
    (model : OneObjectMatrixModel C T w) (X : Bool → C.OneSidedTwistedComplex)
    (built : ∀ i, (X i).BuiltFrom T) : HasMixedCorners (twistedCategory C) X := by
  obtain ⟨F,hF,hull⟩ := model
  obtain ⟨Y, ⟨E⟩, ⟨M⟩⟩ := hull X built
  have bij : ∀ x y, Function.Bijective (F.cohomologyMap x y) := by
    intro x y; cases x; cases y; exact hF
  let G := twistedFunctor CT MF F
  let A := functorPairComparison G (twistedFunctor_cohomologyMap_bijective F bij) Y
  apply E.descend
  apply A.descend
  exact M.exists_corner_of (corner (M.curvature false) (M.curvature true))

theorem mixed_of_twist_corners (side : Bool → O) (U : (twistedCategory C).CohomologicalUnits)
    (hgen : TorusSplitGenerates C U T)
    (corners : ∀ X : Bool → C.OneSidedTwistedComplex, (∀ i, (X i).BuiltFrom T) →
      HasMixedCorners (twistedCategory C) X)
    (hself : ∀ i, Nontrivial (C.HomCohomologyZero (side i) (side i))) :
    Nontrivial (C.HomCohomology (side false) (side true)) := by
  have rs := (torusSplitGenerates_iff_retract_cohomology C U T).mp hgen
  choose X built rr using fun i => rs (side i)
  let r := fun i => Classical.choice (rr i)
  let p i := (show (twistedCategory C).HomCohomologyZero (X i) (X i) from (r i).r ≫ (r i).i).val
  have np i : p i ≠ 0 := by
    let := hself i
    let : Nontrivial ((twistedCategory C).HomCohomologyZero (single C (side i) 0) (single C (side i) 0)) :=
      (singletonHomEquiv C (side i) (side i)).symm.injective.nontrivial
    exact fun h => retract_projection_ne_zero (r i) (Subtype.ext h)
  have ip i : (twistedCategory C).cohomologyComp _ _ _ (p i) (p i) = p i := by
    let proj := (r i).r ≫ (r i).i
    exact ((twistedCategory C).cohomologyCategory_comp U proj proj).symm.trans
      (congrArg Subtype.val (retract_projection_idempotent (r i)))
  have detected := corners X built p np ip
  have result : Nontrivial ((twistedCategory C).HomCohomology
      (single C (side false) 0) (single C (side true) 0)) :=
    (twistedCategory C).nontrivial_of_retract_corner U (r false) (r true) detected
  let := result
  exact (singletonTotalEquiv C (side false) (side true)).injective.nontrivial

/-- Compression in the original source category after Laurent corner detection. -/
theorem mixed_of_laurent_retracts (roots : ι → kˣ) (hr : ∀ i, (roots i : k)^2 = q i)
    (side : Bool → O) (U : (twistedCategory C).CohomologicalUnits)
    (hgen : TorusSplitGenerates C U T) (model : LaurentTorusModel C T q)
    (hself : ∀ i, Nontrivial (C.HomCohomologyZero (side i) (side i))) :
    Nontrivial (C.HomCohomology (side false) (side true)) := by
  exact mixed_of_twist_corners C T side U hgen (matrixModel_corners C T W (laurentCorner roots hr) model) hself

end JainFirst
