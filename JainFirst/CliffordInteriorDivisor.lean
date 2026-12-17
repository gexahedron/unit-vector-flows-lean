module

public import JainFirst.CliffordDivisorCounts
import all JainFirst.CliffordDivisorCounts
import all JainFirst.EquatorDisc
import all JainFirst.EquatorDiscClassification
import all JainFirst.EquatorTorusDisc
import all JainFirst.EquatorTorusModuli
import all JainFirst.EquatorTorusHomology

/-!
# Interior pole insertions in the Clifford hemisphere moduli

We add an interior marked point to the existing one-boundary-marked hemisphere discs,
constrain its image to a factor pole divisor, and quotient by simultaneous holomorphic
reparametrization of both marks. Forgetting the interior mark is an equivalence precisely
for the hemisphere dual to the divisor. The other constrained moduli spaces are empty.

Thus the actual constrained evaluation fibres have cardinal equal to the existing
boundary-fibre cardinal times the relative intersection number. This computes the geometric
incidence count. Identifying this count with an independently constructed closed-open
operation still requires that operation's geometric comparison theorem.
-/

public noncomputable section

open Metric Set TauCeti JainFirst.EquatorTorusDisc
open JainFirst.EquatorJacobian JainFirst.Floer

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- A hemisphere disc meets a pole divisor only if it is the dual hemisphere. -/
theorem poleInsertion_class_eq (u : EquatorTorusDisc n) (v d : Fin n × Bool)
    (hu : u.relClass = hemisphereClass v) {z : ℂ} (hz : z ∈ closedBall 0 1)
    (he : u d.1 z = hemispherePole d.2) : d = v := by
  by_contra hd
  have hzero : hemisphereDegree d.2 (u d.1).relClass = 0 := by
    rw [← u.degree_relClass d, hu, torusHemisphereDegree_hemisphereClass, ite_eq_right hd]
  exact ((u d.1).hemisphereDegree_eq_zero_iff d.2).mp hzero z hz he

/-- In its dual divisor a hemisphere has exactly one interior preimage of the pole. -/
theorem existsUnique_poleInsertion (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hu : u.relClass = hemisphereClass v) :
    ∃! z : Complex.UnitDisc, u v.1 z = hemispherePole v.2 := by
  obtain ⟨c, a, he⟩ := (u.exists_coordinate_normalForm v hu).1
  have h (z : Complex.UnitDisc) : u v.1 z = hemispherePole v.2 ↔ z = a := by
    rw [he (ball_subset_closedBall (mem_ball_zero_iff.mpr z.norm_lt_one)),
      Function.comp_apply, EquatorDisc.standard_apply]
    have hc : (hemisphereChart v.2).symm
        ((c : ℂ) * blaschkeFactor (a : ℂ) z) = hemispherePole v.2 ↔
        (c : ℂ) * blaschkeFactor (a : ℂ) z = 0 := by
      constructor
      · intro h
        simpa only [hemisphereChart_apply_symm, hemisphereChart_pole] using
          congrArg (hemisphereChart v.2) h
      · intro h
        rw [h, hemisphereChart_symm_zero]
    rw [hc, mul_eq_zero, or_iff_right (Circle.coe_ne_zero c),
      blaschkeFactor_eq_zero_iff z.norm_lt_one.le, and_iff_right a.norm_lt_one,
      Complex.UnitDisc.coe_inj]
  exact ⟨a, (h a).mpr rfl, fun z hz ↦ (h z).mp hz⟩

/-- The unique pole insertion has local intersection multiplicity one. -/
theorem poleInsertion_multiplicity (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hu : u.relClass = hemisphereClass v) (z : Complex.UnitDisc)
    (hz : u v.1 z = hemispherePole v.2) : (u v.1).poleMultiplicity v.2 z = 1 := by
  obtain ⟨a, _, ha⟩ := existsUnique_poleInsertion u v hu
  have hp : (u v.1).polePoints v.2 = {(z : ℂ)} := by
    ext w
    constructor
    · rintro ⟨hw, he⟩
      let w' := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
      exact congrArg (fun t : Complex.UnitDisc ↦ (t : ℂ))
        ((ha w' he).trans (ha z hz).symm)
    · rintro rfl
      exact ⟨mem_ball_zero_iff.mpr z.norm_lt_one, hz⟩
  have hfin : ((u v.1).finite_polePoints v.2).toFinset = {(z : ℂ)} := by
    ext w
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    exact Set.ext_iff.mp hp w
  have hdegree : hemisphereDegree v.2 (u v.1).relClass = 1 := by
    rw [← u.degree_relClass v, hu, torusHemisphereDegree_hemisphereClass, ite_eq_left rfl]
  rw [(u v.1).hemisphereDegree_relClass, hfin, Finset.sum_singleton] at hdegree
  exact_mod_cast hdegree

/-- The interior evaluation is transverse to the pole in the marked-point direction:
the derivative of the active holomorphic coordinate never vanishes at the insertion. -/
theorem poleInsertion_deriv_ne_zero (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hu : u.relClass = hemisphereClass v) (z : Complex.UnitDisc)
    (hz : u v.1 z = hemispherePole v.2) :
    deriv (hemisphereChart v.2 ∘ u v.1) z ≠ 0 := by
  have hmem : (z : ℂ) ∈ (u v.1).polePoints v.2 :=
    ⟨mem_ball_zero_iff.mpr z.norm_lt_one, hz⟩
  have hsrc : u v.1 z ∈ (hemisphereChart v.2).source := by
    rw [hz, ← chartAt_hemispherePole]
    exact mem_chart_source ℂ _
  have ha := (u v.1).analyticAt_chart v.2 hmem.1 hsrc
  have ho : analyticOrderAt (hemisphereChart v.2 ∘ u v.1) z = 1 := by
    rw [← Nat.cast_analyticOrderNatAt ((u v.1).poleOrder_ne_top v.2 hmem)]
    change ((u v.1).poleMultiplicity v.2 z : ℕ∞) = 1
    rw [poleInsertion_multiplicity u v hu z hz, Nat.cast_one]
  apply ha.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp
  simpa only [Function.comp_def, hz, hemisphereChart_pole, sub_zero] using ho

/-- A parametrized hemisphere with one boundary mark and one interior mark constrained
to the pole divisor `d`. Only coordinate `d.1` of the interior image is prescribed. -/
abbrev InteriorDivisorDiscs (v d : Fin n × Bool) :=
  {x : MarkedHemisphereDiscs v × Complex.UnitDisc //
    x.1.val.1 d.1 (x.2 : ℂ) = hemispherePole d.2}

/-- Simultaneous reparametrization of a disc and both its boundary and interior marks. -/
def InteriorDivisorReparametrization {v d : Fin n × Bool}
    (x y : InteriorDivisorDiscs v d) : Prop :=
  ∃ f : ℂ → ℂ, IsEquatorDiskAutomorphism f ∧
    f (x.val.1.val.2 : ℂ) = (y.val.1.val.2 : ℂ) ∧
    f (x.val.2 : ℂ) = (y.val.2 : ℂ) ∧
    EqOn x.val.1.val.1.map (y.val.1.val.1.map ∘ f) (closedBall 0 1)

/-- The interior constraint forces the class to be the hemisphere dual to the divisor. -/
theorem InteriorDivisorDiscs.class_eq {v d : Fin n × Bool}
    (x : InteriorDivisorDiscs v d) : d = v :=
  poleInsertion_class_eq x.val.1.val.1 v d x.val.1.property
    (ball_subset_closedBall (mem_ball_zero_iff.mpr x.val.2.norm_lt_one)) x.property

/-- Forgetting the interior mark neither adds nor removes reparametrizations: the mark
is the unique preimage of the pole, so any reparametrization must carry it to the other. -/
theorem interiorDivisorReparametrization_iff {v d : Fin n × Bool}
    (x y : InteriorDivisorDiscs v d) :
    InteriorDivisorReparametrization x y ↔
      MarkedReparametrization x.val.1 y.val.1 := by
  constructor
  · rintro ⟨f, hf, hb, _, he⟩
    exact ⟨f, hf, hb, he⟩
  · rintro ⟨f, hf, hb, he⟩
    refine ⟨f, hf, hb, ?_, he⟩
    have hd := x.class_eq
    subst d
    have hz : f (x.val.2 : ℂ) ∈ ball (0 : ℂ) 1 :=
      hf.choose_spec.1.mapsTo_ball (mem_ball_zero_iff.mpr x.val.2.norm_lt_one)
    let z := Complex.UnitDisc.mk (f x.val.2) (mem_ball_zero_iff.mp hz)
    obtain ⟨a, _, ha⟩ := existsUnique_poleInsertion y.val.1.val.1 v y.val.1.property
    have hez : y.val.1.val.1 v.1 z = hemispherePole v.2 := by
      have h := congrFun
        (he (ball_subset_closedBall (mem_ball_zero_iff.mpr x.val.2.norm_lt_one))) v.1
      exact h.symm.trans x.property
    exact congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ))
      ((ha z hez).trans (ha y.val.2 y.property).symm)

/-- The setoid for simultaneous reparametrization of the disc and both marks. The
preceding theorem identifies its kernel presentation with the geometric relation. -/
@[expose] def interiorDivisorSetoid (v d : Fin n × Bool) :
    Setoid (InteriorDivisorDiscs v d) :=
  Setoid.ker fun x ↦ x.val.1.val.1.boundaryValue x.val.1.val.2

/-- The pole-constrained moduli space with one boundary and one interior mark. -/
@[expose] def InteriorDivisorModuli (v d : Fin n × Bool) :=
  Quotient (interiorDivisorSetoid v d)

/-- The moduli class of a disc with its two marks. -/
@[expose] def InteriorDivisorModuli.mk {v d : Fin n × Bool}
    (x : InteriorDivisorDiscs v d) : InteriorDivisorModuli v d :=
  Quotient.mk (interiorDivisorSetoid v d) x

/-- Equality in the quotient is exactly simultaneous holomorphic reparametrization. -/
theorem InteriorDivisorModuli.mk_eq_mk_iff {v d : Fin n × Bool}
    (x y : InteriorDivisorDiscs v d) :
    InteriorDivisorModuli.mk x = InteriorDivisorModuli.mk y ↔
      InteriorDivisorReparametrization x y := by
  rw [interiorDivisorReparametrization_iff,
    markedReparametrization_iff_boundaryValue_eq]
  exact Quotient.eq

/-- Forget the interior mark, retaining the existing hemisphere moduli class. -/
@[expose] def forgetInteriorDivisor (v d : Fin n × Bool) :
    InteriorDivisorModuli v d → MarkedHemisphereModuli v :=
  Quotient.lift (fun x ↦ MarkedHemisphereModuli.mk x.val.1) fun _ _ h ↦
    Quotient.sound h

/-- Boundary evaluation on the actual pole-constrained moduli. -/
@[expose] def interiorDivisorEvaluation (v d : Fin n × Bool) :
    InteriorDivisorModuli v d → (Fin n → Circle) :=
  hemisphereEvaluationEquiv v ∘ forgetInteriorDivisor v d

/-- On representatives, constrained evaluation evaluates the original boundary mark. -/
@[simp] theorem interiorDivisorEvaluation_mk {v d : Fin n × Bool}
    (x : InteriorDivisorDiscs v d) :
    interiorDivisorEvaluation v d (InteriorDivisorModuli.mk x) =
      x.val.1.val.1.boundaryValue x.val.1.val.2 := by
  exact hemisphereEvaluationEquiv_mk x.val.1

/-- The constrained quotient forgets injectively into the existing boundary-marked one. -/
theorem forgetInteriorDivisor_injective (v d : Fin n × Bool) :
    Function.Injective (forgetInteriorDivisor v d) := by
  intro x y
  induction x using Quotient.ind with
  | _ x =>
    induction y using Quotient.ind with
    | _ y =>
      intro h
      change MarkedHemisphereModuli.mk x.val.1 = MarkedHemisphereModuli.mk y.val.1 at h
      exact Quotient.sound (@Quotient.exact _ (markedHemisphereSetoid v) _ _ h)

/-- Every boundary-marked disc in the dual hemisphere has its unique pole insertion. -/
theorem forgetInteriorDivisor_surjective (v : Fin n × Bool) :
    Function.Surjective (forgetInteriorDivisor v v) := by
  intro m
  induction m using Quotient.ind with
  | _ x =>
    obtain ⟨z, hz, _⟩ := existsUnique_poleInsertion x.val.1 v x.property
    exact ⟨InteriorDivisorModuli.mk ⟨(x, z), hz⟩, rfl⟩

/-- For the dual hemisphere, forgetting the interior mark is an equivalence of the
actual constrained quotient with the integrated boundary-marked moduli space. -/
def interiorDivisorForgetEquiv (v : Fin n × Bool) :
    InteriorDivisorModuli v v ≃ MarkedHemisphereModuli v :=
  Equiv.ofBijective (forgetInteriorDivisor v v)
    ⟨forgetInteriorDivisor_injective v v, forgetInteriorDivisor_surjective v⟩

/-- A divisor constraint has no solutions in any other hemisphere class. -/
theorem isEmpty_interiorDivisorModuli (v d : Fin n × Bool) (hd : d ≠ v) :
    IsEmpty (InteriorDivisorModuli v d) := by
  refine ⟨fun m ↦ ?_⟩
  induction m using Quotient.ind with
  | _ x => exact hd x.class_eq

instance (v d : Fin n × Bool) : TopologicalSpace (InteriorDivisorModuli v d) :=
  inferInstanceAs (TopologicalSpace (Quotient (interiorDivisorSetoid v d)))

private def standardInteriorDivisor (v : Fin n × Bool) (p : Fin n → Circle) :
    InteriorDivisorDiscs v v :=
  ⟨(EquatorTorusDisc.standardMarked v p, 0), by
    simp [EquatorTorusDisc.standardMarked, standardThrough]⟩

private theorem continuous_standardInteriorDivisor (v : Fin n × Bool) :
    Continuous (standardInteriorDivisor v) :=
  ((EquatorTorusDisc.continuous_standardMarked v).prodMk continuous_const).subtype_mk _

/-- Forgetting the pole mark is a homeomorphism for the natural quotient topologies. -/
def interiorDivisorForgetHomeomorph (v : Fin n × Bool) :
    InteriorDivisorModuli v v ≃ₜ MarkedHemisphereModuli v where
  toEquiv := interiorDivisorForgetEquiv v
  continuous_toFun := by
    exact ((continuous_quotient_mk' (s := markedHemisphereSetoid v)).comp
      (continuous_fst.comp continuous_subtype_val)).quotient_lift
        (s := interiorDivisorSetoid v v) (fun _ _ h ↦ Quotient.sound h)
  continuous_invFun := by
    have he : (interiorDivisorForgetEquiv v).symm = fun m ↦
        InteriorDivisorModuli.mk
          (standardInteriorDivisor v (hemisphereEvaluationEquiv v m)) := by
      funext m
      apply (interiorDivisorForgetEquiv v).injective
      rw [Equiv.apply_symm_apply]
      apply (hemisphereEvaluationEquiv v).injective
      exact (boundaryValue_standardThrough v _).symm
    change Continuous ((interiorDivisorForgetEquiv v).symm : _ → _)
    rw [he]
    exact (continuous_quotient_mk' (s := interiorDivisorSetoid v v)).comp
      ((continuous_standardInteriorDivisor v).comp
        (hemisphereEvaluationHomeomorph v).continuous)

/-- The pole-constrained evaluation quotient is homeomorphic to the same product torus
as the original hemisphere evaluation. Its topology comes from actual marked discs. -/
def interiorDivisorEvaluationHomeomorph (v : Fin n × Bool) :
    InteriorDivisorModuli v v ≃ₜ (Fin n → Circle) :=
  (interiorDivisorForgetHomeomorph v).trans (hemisphereEvaluationHomeomorph v)

/-- The homeomorphism is the boundary evaluation on the constrained quotient. -/
theorem interiorDivisorEvaluationHomeomorph_apply (v : Fin n × Bool)
    (m : InteriorDivisorModuli v v) :
    interiorDivisorEvaluationHomeomorph v m = interiorDivisorEvaluation v v m := by
  unfold interiorDivisorEvaluationHomeomorph interiorDivisorForgetHomeomorph
    interiorDivisorForgetEquiv interiorDivisorEvaluation
  rfl

/-- The actual boundary-evaluation fibre with an interior divisor insertion. -/
abbrev InteriorDivisorFibre (v d : Fin n × Bool) (p : Fin n → Circle) :=
  {m : InteriorDivisorModuli v d // interiorDivisorEvaluation v d m = p}

instance (v d : Fin n × Bool) (p : Fin n → Circle) :
    Finite (InteriorDivisorFibre v d p) := by
  let f : InteriorDivisorFibre v d p →
      {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p} :=
    fun x ↦ ⟨forgetInteriorDivisor v d x.val, x.property⟩
  have : Finite {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p} :=
    Finite.of_equiv PUnit (hemisphereEvaluationFibreEquiv v p).symm
  exact Finite.of_injective f fun x y h ↦
    Subtype.ext (forgetInteriorDivisor_injective v d (congrArg Subtype.val h))

/-- The constrained fibre in the dual hemisphere is equivalent to the integrated
unconstrained boundary-evaluation fibre. -/
def interiorDivisorFibreEquiv (v : Fin n × Bool) (p : Fin n → Circle) :
    InteriorDivisorFibre v v p ≃
      {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p} :=
  (interiorDivisorForgetEquiv v).subtypeEquiv fun _ ↦ Iff.rfl

/-- Every pole-constrained fibre has cardinal one in its dual class and zero elsewhere. -/
theorem card_interiorDivisorFibre (v d : Fin n × Bool) (p : Fin n → Circle) :
    Nat.card (InteriorDivisorFibre v d p) = if d = v then 1 else 0 := by
  classical
  by_cases hd : d = v
  · subst d
    rw [ite_eq_left rfl, Nat.card_congr (interiorDivisorFibreEquiv v p)]
    exact hemisphereFibreCard_eq_one v p
  · let := isEmpty_interiorDivisorModuli v d hd
    rw [ite_eq_right hd]
    simp

/-- The geometric interior-insertion count equals the boundary-fibre count multiplied
by the complex-oriented relative intersection number, class by class. -/
theorem card_interiorDivisorFibre_eq_intersection (v d : Fin n × Bool)
    (p : Fin n → Circle) :
    (Nat.card (InteriorDivisorFibre v d p) : ℤ) =
      hemisphereFibreCard v p * torusHemisphereDegree d (hemisphereClass v) := by
  rw [card_interiorDivisorFibre, hemisphereFibreCard_eq_one, Nat.cast_one, one_mul,
    torusHemisphereDegree_hemisphereClass]
  split_ifs <;> rfl

section Counts

variable {K : Type} [Field K]

/-- The universal weighted count of the finite, actual interior-divisor evaluation fibres.
In characteristic two this is the unsigned geometric incidence count. -/
def interiorDivisorDiscCount (q : Fin n → K) (p : Fin n → Circle)
    (d : Fin n × Bool) : Laurent (Fin n) K :=
  ∑ v : Fin n × Bool, Nat.card (InteriorDivisorFibre v d p) •
    equatorUniversalHemisphereWeight q v

/-- The geometric incidence count equals the intersection-weighted boundary-fibre count.
This proves the divisor counting identity without assuming a closed-open map. -/
theorem interiorDivisorDiscCount_eq_universalDivisorDiscCount (q : Fin n → K)
    (p : Fin n → Circle) (d : Fin n × Bool) :
    interiorDivisorDiscCount q p d = universalDivisorDiscCount q p d := by
  classical
  unfold interiorDivisorDiscCount universalDivisorDiscCount
  apply Finset.sum_congr rfl
  intro v _
  rw [card_interiorDivisorFibre, hemisphereFibreCard_eq_one, one_nsmul,
    torusHemisphereDegree_hemisphereClass]
  split_ifs <;> simp

/-- The actual interior-insertion count selects the universal weight of the dual disc. -/
theorem interiorDivisorDiscCount_eq_weight (q : Fin n → K) (p : Fin n → Circle)
    (d : Fin n × Bool) :
    interiorDivisorDiscCount q p d = equatorUniversalHemisphereWeight q d := by
  rw [interiorDivisorDiscCount_eq_universalDivisorDiscCount,
    universalDivisorDiscCount_eq_weight]

/-- Either pole representative of a factor point class gives its Laurent coordinate
after quotienting by the actual logarithmic equations. -/
theorem interiorDivisorDiscCount_class (q : Fin n → K) (p : Fin n → Circle)
    (d : Fin n × Bool) :
    Ideal.Quotient.mk (laurentCriticalIdeal q) (interiorDivisorDiscCount q p d) =
      jacobianCoordinate q d.1 := by
  rw [interiorDivisorDiscCount_eq_universalDivisorDiscCount,
    universalDivisorDiscCount_class]

/-- Summing all actual pole insertions recovers the integrated Laurent potential. -/
theorem sum_interiorDivisorDiscCount (q : Fin n → K) (p : Fin n → Circle) :
    (∑ d : Fin n × Bool, interiorDivisorDiscCount q p d) = laurentPotential q := by
  simp_rw [interiorDivisorDiscCount_eq_universalDivisorDiscCount]
  exact sum_universalDivisorDiscCount q p

/-- The remaining comparison with a separately constructed closed-open map is explicit:
its divisor values must be the actual two-mark incidence counts computed above. -/
theorem divisorDiscFormula_of_interiorInsertions (q : Fin n → K) (p : Fin n → Circle)
    (CO : SphereQuantumPresentation q → LaurentJacobian q)
    (hInsertion : ∀ d : Fin n × Bool, CO (pointClass q d.1) =
      Ideal.Quotient.mk (laurentCriticalIdeal q) (interiorDivisorDiscCount q p d)) :
    DivisorDiscFormula q p CO := by
  intro d
  rw [hInsertion d, interiorDivisorDiscCount_eq_universalDivisorDiscCount]

end Counts

end JainFirst.CliffordClosedOpen
