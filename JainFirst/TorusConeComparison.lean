module

public import JainFirst.EquatorLocalPolynomial
public import JainFirst.ConeMatherDoubling
public import JainFirst.TorusRestriction
public import JainFirst.Floer.V3.Envelope
public import JainFirst.MirrorSplitGeneration
public import JainFirst.MatrixFactorizationDG
import all JainFirst.TwistedComplexComparison
import all JainFirst.Floer.V3.Envelope
import all JainFirst.LocalizedMirrorFunctor

/-! # Nonorthogonality via a one-object functor and finite cones (§3.2) -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Idempotents TauCeti JainFirst.Floer.V3
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k O : Type} [Field k] [CharP k 2]
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q) (T : O)

variable {R : Type} [CommRing R] [Algebra k R] [CharP R 2] [IsRegularLocalRing R] (W : R)
local notation "CT" => torusRestriction C T
local notation "MF" => (MatrixFactorization.dgCategoryOver (K := k) (w := W)).toAInfinity

/-- Realization takes a finite twisted complex of finite-free factorizations
to its block totalization. The Hom comparison concerns these finite sums. -/
def FiniteMFRealization : Prop :=
  ∃ total : (MF).OneSidedTwistedComplex → TauCeti.MatrixFactorization R W,
    ∀ X Y, Nonempty (TwistedHomCohomology X Y ≃ₗ[k] (MF).HomCohomology (total X) (total Y))

/-- The two source retracts give the cones of their complementary projections.
The Hom from P⊕P[1] to Q⊕Q[1] has four copies of the total Hom from P to Q.
The cone comparison in the native twisted category is a remaining input. -/
def RetractConeComparison (side : Bool → O) (U : (twistedCategory C).CohomologicalUnits) : Prop :=
  ∀ (X : Bool → C.OneSidedTwistedComplex) (_ : ∀ b, (X b).BuiltFrom T)
    (_ : ∀ b, Retract (original C U (side b)) ((toKaroubi _).obj ⟨X b⟩)),
    ∃ Y : Bool → (CT).OneSidedTwistedComplex, ∀ i j,
      Nonempty (TwistedHomCohomology (Y i) (Y j) ≃ₗ[k] (Fin 4 → C.HomCohomology (side i) (side j)))

/-- Only the torus carries a geometric mirror functor. Its full path extension
and the finite filtration prove Hom bijectivity on the two source cones. -/
theorem mixed_of_torusCones (side : Bool → O) (U : (twistedCategory C).CohomologicalUnits)
    (hgen : TorusSplitGenerates C U T) (hcone : RetractConeComparison C T side U)
    (F : (CT).ParityFunctor MF) (hF : Function.Bijective (F.cohomologyMap () ()))
    (htotal : FiniteMFRealization (k := k) W)
    (hself : ∀ b, Nontrivial (C.HomCohomology (side b) (side b))) :
    Nontrivial (C.HomCohomology (side false) (side true)) := by
  classical
  have r := (torusSplitGenerates_iff_retract_twisted C U T).mp hgen
  choose X built retract using fun b => r (side b)
  obtain ⟨Y, hY⟩ := hcone X built (fun b => Classical.choice (retract b))
  obtain ⟨total, ht⟩ := htotal
  let L b := total (map F (Y b))
  let e (i j : Bool) : (Fin 4 → C.HomCohomology (side i) (side j)) ≃ₗ[k]
      (MF).HomCohomology (L i) (L j) :=
    (Classical.choice (hY i j)).symm.trans
      ((LinearEquiv.ofBijective _ (mapHomCohomology_bijective_of_builtFrom F () hF
        (Y i) (Y j) (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _))).trans
        (Classical.choice (ht _ _)))
  have self (b : Bool) : Nontrivial ((MF).HomCohomology (L b) (L b)) := by
    let := hself b
    exact (e b b).injective.nontrivial
  have mixed := exists_nonzero_floer_of_periodicComparison MF id
    (MatrixFactorization.dgCohomologyEquivOver (K := k) (w := W)) (L false) (L true)
    ((nontrivial_homCohomology_iff MF _ _).mp (self false))
    ((nontrivial_homCohomology_iff MF _ _).mp (self true))
  have hm := (nontrivial_homCohomology_iff MF _ _).mpr mixed
  by_contra! h
  let := h
  exact (not_subsingleton_iff_nontrivial.mpr hm) ((e false true).symm.injective.subsingleton)

end JainFirst
