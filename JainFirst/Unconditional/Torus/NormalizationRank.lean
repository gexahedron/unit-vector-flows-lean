module

public import JainFirst.PaperFaithful.CO.GraphTorus
public import JainFirst.Floer.Cards.TorusAlgebraBaseChange
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Finite
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.KoszulJacobian
import all JainFirst.CurvedAInfinity
import all JainFirst.FloerCountData

/-!
# What the linear C06 normalization demands of the universal torus chords

`CO.UniversalTorusNormalization` contains a linear equivalence of chain modules from the
completed Koszul model to the actual universal-torus self complex, whose underlying module
is free on the actual chords `D.Generators none none`. The completed Koszul model is free
of rank `2 ^ card (Dart E)` over the critical completion. Hence the old premise forces the
selected torus self pair to have exactly `2 ^ card (Dart E)` chords. Any datum with an
additional acyclic chord pair makes the old premise false, although Floer cohomology is
unchanged. This is the precise chain-rank risk recorded for C06.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap Module
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.EquatorJacobian JainFirst.Koszul
open JainFirst.CliffordClosedOpen JainFirst.PaperFaithful JainFirst.PaperFaithful.CO
open scoped BigOperators TensorProduct

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

section Parity

variable (R ι : Type) [CommRing R] [Fintype ι]

/-- Coordinates of a parity term of the folded Koszul complex: one free coefficient for
each subset of the indicated parity. -/
def parityCoordinates (p : ZMod 2) :
    paritySubmodule R ι p ≃ₗ[R] ({K : Finset ι // (K.card : ZMod 2) = p} → R) where
  toFun x K := (x : Finset ι → R) K.1
  invFun y := ⟨fun K ↦ if h : (K.card : ZMod 2) = p then y ⟨K, h⟩ else 0,
    fun _ hK ↦ by simp [hK]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    funext K
    by_cases h : (K.card : ZMod 2) = p
    · simp [h]
    · simp [h, x.2 K h]
  right_inv y := by
    funext K
    simp [K.2]

instance paritySubmodule_free (p : ZMod 2) : Module.Free R (paritySubmodule R ι p) :=
  Module.Free.of_equiv (parityCoordinates R ι p).symm

instance paritySubmodule_finite (p : ZMod 2) : Module.Finite R (paritySubmodule R ι p) :=
  Module.Finite.equiv (parityCoordinates R ι p).symm

/-- Each parity term is free on the subsets of that parity. -/
theorem finrank_paritySubmodule [Nontrivial R] (p : ZMod 2) :
    finrank R (paritySubmodule R ι p) =
      Fintype.card {K : Finset ι // (K.card : ZMod 2) = p} := by
  rw [(parityCoordinates R ι p).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The two parity terms together have one coefficient for every subset. -/
theorem card_even_add_card_odd :
    Fintype.card {K : Finset ι // (K.card : ZMod 2) = 0} +
      Fintype.card {K : Finset ι // (K.card : ZMod 2) = 1} = 2 ^ Fintype.card ι := by
  rw [← Fintype.card_finset, ← Fintype.card_sum]
  refine Fintype.card_congr ((Equiv.sumCongr (Equiv.refl _)
    (Equiv.subtypeEquivRight fun K ↦ ?_)).trans
      (Equiv.sumCompl fun K : Finset ι ↦ (K.card : ZMod 2) = 0))
  generalize (K.card : ZMod 2) = c
  rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with h | h <;> simp [h]

end Parity

section Koszul

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
  (roots : ι → kˣ) (q : ι → k)

omit [DecidableEq ι] in
/-- The critical completion is a nontrivial ring: it has characteristic two. -/
theorem completion_nontrivial : Nontrivial (Completion roots) :=
  CharP.nontrivial_of_char_ne_one (v := 2) (by norm_num)

omit [Fintype ι] [DecidableEq ι] in
/-- The Laurent coefficient ring is nontrivial: it has characteristic two. -/
theorem laurent_nontrivial : Nontrivial (Laurent ι k) :=
  CharP.nontrivial_of_char_ne_one (v := 2) (by norm_num)

/-- The literal completed Koszul term is the algebra base change of its parity term. -/
def completedKoszulTermEquiv (p : ZMod 2) :
    (completedTorusComplex roots (koszulComplex ι q)).X p ≃ₗ[Completion roots]
      Completion roots ⊗[Laurent ι k] paritySubmodule (Laurent ι k) ι p :=
  (ModuleCat.extendScalarsAlgebraMapIso (S := Completion roots)
    ((koszulComplex ι q).X p)).toLinearEquiv

instance completedKoszul_term_free (p : ZMod 2) :
    Module.Free (Completion roots) ((completedTorusComplex roots (koszulComplex ι q)).X p) :=
  Module.Free.of_equiv (completedKoszulTermEquiv roots q p).symm

instance completedKoszul_term_finite (p : ZMod 2) :
    Module.Finite (Completion roots) ((completedTorusComplex roots (koszulComplex ι q)).X p) :=
  have : Module.Finite (Completion roots)
      (Completion roots ⊗[Laurent ι k] paritySubmodule (Laurent ι k) ι p) :=
    Module.Finite.base_change (Laurent ι k) (Completion roots) _
  Module.Finite.equiv (completedKoszulTermEquiv roots q p).symm

/-- Each completed Koszul term is free of the rank of its Laurent parity term. -/
theorem finrank_completedKoszul_term (p : ZMod 2) :
    finrank (Completion roots) ((completedTorusComplex roots (koszulComplex ι q)).X p) =
      Fintype.card {K : Finset ι // (K.card : ZMod 2) = p} := by
  have := completion_nontrivial roots
  have := laurent_nontrivial (k := k) (ι := ι)
  rw [(completedKoszulTermEquiv roots q p).finrank_eq]
  exact (Module.finrank_baseChange (R := Completion roots) (S := Laurent ι k)
    (M' := paritySubmodule (Laurent ι k) ι p)).trans (finrank_paritySubmodule _ _ p)

/-- The completed Koszul model of the C06 normalization is free of rank `2 ^ card ι`. -/
theorem finrank_periodicTotal_completedKoszul :
    finrank (Completion roots) (PeriodicTotal (completedTorusComplex roots (koszulComplex ι q))) =
      2 ^ Fintype.card ι := by
  have := completion_nontrivial roots
  rw [Module.finrank_prod, finrank_completedKoszul_term, finrank_completedKoszul_term,
    card_even_add_card_odd]

end Koszul


section Graph

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance normalizationRankUniversalGenerators :
    ∀ X Y : Unit, Fintype ((universalGeometry G D).Generators X Y) :=
  fun _ _ ↦ inferInstanceAs (Fintype (D.Generators none none))

variable (pole : Dart E → UnitSphere)
  (fT : PositiveRigidFiniteness (universalGeometry G D))
  (hT : V3.CountParity (universalGeometry G D) fT)
  (hbT : RingWeightedBoundary (universalGeometry G D) fT (universalWeight G q βV βE))
  (PT : DiscChoices (universalGeometry G D))
  (fCOT : IncidenceFinite (universalGeometry G D) PT (quantumIncidence pole))
  (hCOTpar : CO.CountParity (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE))
  (hCOTbdy : ClosedOpenBoundary (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE) (universalCategory G q βV βE D fT hT hbT) ())

/-- The actual universal-torus self chain module is free on the selected torus chords. -/
theorem finrank_universalSelfChains :
    finrank (Completion (criticalRoots q))
      ((FloerCountData.cochainQuiver (R := Completion (criticalRoots q))
        (universalGeometry G D).degree).hom () ()) =
      Fintype.card (D.Generators none none) := by
  have := completion_nontrivial (criticalRoots q)
  exact Module.finrank_finsupp_self (Completion (criticalRoots q))

/-- C06 rank test. The old linear normalization forces exactly `2 ^ card (Dart E)` chords
for the selected universal torus self pair. An additional acyclic chord pair therefore
falsifies `CO.UniversalTorusNormalization`. -/
theorem card_universalGenerators_of_normalization
    (h : CO.UniversalTorusNormalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Fintype.card (D.Generators none none) = 2 ^ Fintype.card (Dart E) := by
  classical
  obtain ⟨_, model, _⟩ := h
  have := completion_nontrivial (criticalRoots q)
  rw [← finrank_universalSelfChains G q D, ← model.finrank_eq]
  exact finrank_periodicTotal_completedKoszul (criticalRoots q) _

/-- Contrapositive form of the C06 rank test. -/
theorem not_normalization_of_card_ne
    (hcard : Fintype.card (D.Generators none none) ≠ 2 ^ Fintype.card (Dart E)) :
    ¬ CO.UniversalTorusNormalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy :=
  fun h ↦ hcard (card_universalGenerators_of_normalization G q βV βE D pole fT hT hbT PT fCOT
    hCOTpar hCOTbdy h)

end Graph

end JainFirst.Unconditional.Torus
