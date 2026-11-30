module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
public import JainFirst.PaperFaithful.Pearl2.Unary
import all JainFirst.PaperFaithful.Pearl2.ZeroClass

/-!
# Selecting the actual trine first unary operation

The distinguished slot is the physical unbroken pearl-string fibre with its
own holomorphic maps, trajectory equations and integral class sum. The other
slots use explicitly supplied data. The constructed pure-flow fibres can be
retained in the compatible unary and binary slots.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection

open Pearl FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false

abbrev Family := Pearl.OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology

/-- The first Maslov-two entry has one input of degree one and output degree zero. -/
@[expose] def FirstSlot (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) : Prop :=
  n = 1 ∧ z = 0 ∧ ∀ j, x j = 1

theorem firstSlot : FirstSlot 1 ![1] 0 := by
  refine ⟨rfl, rfl, fun j ↦ ?_⟩
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

/-- The distinguished slot is made of the actual unbroken first-entry objects.
The other slots retain the supplied configurations and original classes. -/
@[expose] def withFirstEntry (D : Family) : Family where
  moduli n x z := {_a : FirstUnaryStrings.Fibre // FirstSlot n x z} ⊕
    {_a : D.moduli n x z // ¬ FirstSlot n x z}
  relClass n x z := Sum.elim (fun a ↦ a.val.2.val.relClass) (fun a ↦ D.relClass n x z a.val)

/-- The first entry of the selected operation family is exactly the actual unbroken strings. -/
def firstEntryEquiv (D : Family) :
    (withFirstEntry D).moduli 1 ![1] 0 ≃ FirstUnaryStrings.Fibre where
  toFun
    | .inl a => a.val
    | .inr a => (a.property firstSlot).elim
  invFun a := .inl ⟨a, firstSlot⟩
  left_inv := by
    intro a
    rcases a with a | a
    · rfl
    · exact (a.property firstSlot).elim
  right_inv _ := rfl

theorem firstEntryEquiv_relClass (D : Family) (a : (withFirstEntry D).moduli 1 ![1] 0) :
    (withFirstEntry D).relClass 1 ![1] 0 a = (firstEntryEquiv D a).2.val.relClass := by
  rcases a with a | a
  · rfl
  · exact (a.property firstSlot).elim

theorem firstEntry_card (D : Family) : Nat.card ((withFirstEntry D).moduli 1 ![1] 0) = 3 :=
  (Nat.card_congr (firstEntryEquiv D)).trans FirstUnaryStrings.card_fibre

/-- The other operation slots retain their original actual carrier. -/
def otherEntryEquiv (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : ¬ FirstSlot n x z) : (withFirstEntry D).moduli n x z ≃ D.moduli n x z where
  toFun
    | .inl a => (h a.property).elim
    | .inr a => a.val
  invFun a := .inr ⟨a, h⟩
  left_inv := by
    intro a
    rcases a with a | a
    · exact (h a.property).elim
    · rfl
  right_inv _ := rfl

theorem otherEntryEquiv_relClass (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : ¬ FirstSlot n x z) (a : (withFirstEntry D).moduli n x z) :
    (withFirstEntry D).relClass n x z a = D.relClass n x z (otherEntryEquiv D n x z h a) := by
  rcases a with a | a
  · exact (h a.property).elim
  · rfl

/-- The component map used in the operation is a representative of the original
marked disc orbit. The checked first entry has one such orbit and no inner arcs. -/
@[expose] def firstDiscs (a : FirstUnaryStrings.Fibre) : List TrineDisc :=
  [(a.2.val.disc 0).representative.map]

theorem firstDiscs_relClass (a : FirstUnaryStrings.Fibre) :
    a.2.val.relClass = ∑ j : Fin (firstDiscs a).length, ((firstDiscs a).get j).val.relClass := by
  obtain ⟨n, a, hμ⟩ := a
  have hn := a.intermediate_count_eq_zero hμ
  subst n
  simp [firstDiscs, FirstUnaryStrings.PearlString.relClass, (a.disc 0).representative.class_eq]

/-- The family keeps the actual component maps in both branches. -/
@[expose] def withFirstEntryDiscs (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) : (withFirstEntry D).moduli n x z → List TrineDisc :=
  Sum.elim (fun a ↦ firstDiscs a.val) (fun a ↦ discs n x z a.val)

theorem withFirstEntry_discClassAccounting (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (h : OperationFamily.DiscClassAccounting D discs) :
    OperationFamily.DiscClassAccounting (withFirstEntry D) (withFirstEntryDiscs D discs) := by
  intro n x z a
  rcases a with a | a
  · exact firstDiscs_relClass a.val
  · exact h n x z a.val

theorem withFirstEntry_finite (D : Family) (h : D.FiniteFibres) : (withFirstEntry D).FiniteFibres := by
  intro n x z
  let : Finite FirstUnaryStrings.Fibre := Nat.finite_of_card_ne_zero (by
    rw [FirstUnaryStrings.card_fibre]
    decide)
  let := h n x z
  change Finite (_ ⊕ {a : D.moduli n x z // ¬ FirstSlot n x z})
  infer_instance

theorem withFirstEntry_rigidIndex (D : Family)
    (h : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom) :
    (withFirstEntry D).RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom := by
  intro n x z a
  rcases a with a | a
  · obtain ⟨hn, hz, hx⟩ := a.property
    have hm : trineRelativeMaslov a.val.2.val.relClass = 2 := a.val.2.property
    refine ⟨?_, ?_, fun hzero ↦ by omega⟩
    · change 0 ≤ trineRelativeMaslov a.val.2.val.relClass
      rw [hm]
      norm_num
    · change (z.val : ℤ) + trineRelativeMaslov a.val.2.val.relClass =
        (∑ j, ((x j).val : ℤ)) + 2 - n
      subst n
      rw [hm, hz, Fin.sum_univ_one, hx 0]
      norm_num
  · exact h n x z a.val

/-- The actual first-entry equivalence required by `MorseAssembly`. -/
def eFirst (D : Family) : (withFirstEntry D).moduli 1 ![1] 0 ≃
    Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i :=
  (firstEntryEquiv D).trans FirstUnaryStrings.equivIncidence

theorem eFirst_relClass (D : Family) (a : (withFirstEntry D).moduli 1 ![1] 0) :
    (withFirstEntry D).relClass 1 ![1] 0 a = trineDiagonalBasis (eFirst D a).1 :=
  (firstEntryEquiv_relClass D a).trans (FirstUnaryStrings.equivIncidence_relClass (firstEntryEquiv D a))

/-- The existing first-incidence count obligation for the selected physical entry. -/
theorem triangleFirstIncidence (D : Family) : Pearl.TriangleFirstIncidence (withFirstEntry D)
    Pearl.triangleDegreeOne (triangleClasswiseSecondEvaluationCycle Incidence.axialBasePoint) := by
  refine triangleFirstIncidence_of_evaluationEquivalence (withFirstEntry D) Incidence.axialBasePoint
    Pearl.triangleDegreeOne Pearl.triangleDegreeOne_ne_zero _ (fun _ ↦ rfl)
    ((eFirst D).trans Incidence.twoMarkedIncidenceEquivEvaluationFibre) ?_
  intro a
  exact (eFirst_relClass D a).trans
    (Incidence.twoMarkedIncidenceEquivEvaluationFibre_class (eFirst D a)).symm

private def emptyDiscsOtherEquiv (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) (h : ¬ FirstSlot n x z) :
    {a : (withFirstEntry D).moduli n x z //
      nonconstantTriangleDiscs (withFirstEntryDiscs D discs n x z a) = []} ≃
    {a : D.moduli n x z // nonconstantTriangleDiscs (discs n x z a) = []} :=
  (otherEntryEquiv D n x z h).subtypeEquiv fun a ↦ by
    rcases a with a | a
    · exact (h a.property).elim
    · rfl

/-- The first unary entry and the previously constructed pure-flow slots in one
selected family. All remaining configuration data are explicit parameters. -/
@[expose] def withLocalEntries (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    Family := withFirstEntry (withPureLowArity D discs)

@[expose] def withLocalEntriesDiscs (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    ∀ n x z, (withLocalEntries D discs).moduli n x z → List TrineDisc :=
  withFirstEntryDiscs (withPureLowArity D discs) (withPureLowArityDiscs D discs)

/-- The existing actual unary Morse trajectories remain the zero-class fibre at
every compatible label. -/
def withLocalEntries_eMorse (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i z : Fin 4) (h : i.val + 1 = z.val) :
    {a : (withLocalEntries D discs).moduli 1 ![i] z //
      nonconstantTriangleDiscs (withLocalEntriesDiscs D discs 1 ![i] z a) = []} ≃
    trineShearMorseField_adapted.morseTrajectorySlice
      (trineShearMorsePoint z) (trineShearMorsePoint i) :=
  (emptyDiscsOtherEquiv (withPureLowArity D discs) (withPureLowArityDiscs D discs) 1 ![i] z (by
    intro hs
    have hz := hs.2.1
    subst z
    change i.val + 1 = 0 at h
    omega)).trans (withPureLowArity_eMorse D discs i z h)

/-- The existing actual Y-trees remain the zero-class fibre at every compatible label. -/
def withLocalEntries_eCup (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i j z : Fin 4) (h : i.val + j.val = z.val) :
    {a : (withLocalEntries D discs).moduli 2 ![i, j] z //
      nonconstantTriangleDiscs (withLocalEntriesDiscs D discs 2 ![i, j] z a) = []} ≃ Cup.FlowFibre i j z :=
  (emptyDiscsOtherEquiv (withPureLowArity D discs) (withPureLowArityDiscs D discs) 2 ![i, j] z
    (fun hs ↦ by have hn := hs.1; omega)).trans (withPureLowArity_eCup D discs i j z h)

theorem withLocalEntries_firstIncidence (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    Pearl.TriangleFirstIncidence (withLocalEntries D discs) Pearl.triangleDegreeOne
      (triangleClasswiseSecondEvaluationCycle Incidence.axialBasePoint) :=
  triangleFirstIncidence (withPureLowArity D discs)

end JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
