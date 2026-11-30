module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCentralGraft
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Disc
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily

/-! The actual node surgery identifies the ordered native split source
modulo independent biholomorphic changes of each marked component. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

open OrdinaryUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct} {port : Fin 3}

local notation "Λ" => IntegralTrineRelativeSecondHomology
local notation "DiscMap" => HolomorphicDisc triangleModel triangle J

/-- Marked conformal reparametrization stated across two integral class indices. -/
@[expose] def SameOrderedDisc {k : ℕ} {B C : Λ}
    (u : MarkedDisc (L := triangle) J k B) (v : MarkedDisc (L := triangle) J k C) : Prop :=
  ∃ f : DiscAutomorphism, EqOn u.map.val (v.map.val ∘ f.toFun) closedDisc ∧
    ∀ i, f.toFun (u.mark i) = v.mark i

private def classOrbit {k : ℕ} {B : Λ} (u : MarkedDisc (L := triangle) J k B) :
    Σ C : Λ, DiscModuli (L := triangle) J k C :=
  ⟨B, Quotient.mk _ u⟩

private theorem sameOrderedDisc_iff_classOrbit_eq {k : ℕ} {B C : Λ}
    (u : MarkedDisc (L := triangle) J k B) (v : MarkedDisc (L := triangle) J k C) :
    SameOrderedDisc u v ↔ classOrbit u = classOrbit v := by
  constructor
  · intro h
    have hBC : B = C := by
      obtain ⟨f, hf, _⟩ := h
      calc
        B = u.map.val.relClass := u.class_eq.symm
        _ = (v.map.val.precompose f).relClass := V4.disc_relClass_eq_of_eqOn hf
        _ = v.map.val.relClass := v.map.val.relClass_reparametrize f
        _ = C := v.class_eq
    subst C
    exact congrArg (Sigma.mk B) (Quotient.sound h)
  · intro h
    change (⟨B, Quotient.mk _ u⟩ : Σ B : Λ, DiscModuli (L := triangle) J k B) =
      ⟨C, Quotient.mk _ v⟩ at h
    obtain ⟨hBC, hv⟩ := Sigma.mk.inj h
    subst C
    exact Quotient.exact (eq_of_heq hv)

private def coreClassOrbit (c : Core J) :
    Σ B : Λ, DiscModuli (L := triangle) J 3 B := ⟨c.relClass, c.orbit⟩

private def beadClassOrbit (b : Bead J) :
    Σ B : Λ, DiscModuli (L := triangle) J 2 B := ⟨b.relClass, b.orbit⟩

private theorem coreClassOrbit_injective : Injective (coreClassOrbit (J := J)) := by
  rintro ⟨B, u, hu⟩ ⟨C, v, hv⟩ h
  change Sigma.mk B u = Sigma.mk C v at h
  obtain ⟨hBC, he⟩ := Sigma.mk.inj h
  subst C
  cases eq_of_heq he
  rfl

private theorem beadClassOrbit_injective : Injective (beadClassOrbit (J := J)) := by
  rintro ⟨B, u, hu⟩ ⟨C, v, hv⟩ h
  change Sigma.mk B u = Sigma.mk C v at h
  obtain ⟨hBC, he⟩ := Sigma.mk.inj h
  subst C
  cases eq_of_heq he
  rfl

private theorem zeroArm_ext {a b : ZeroArmIncidence J port}
    (hc : a.core = b.core) (hb : a.bead = b.bead) : a = b := by
  cases a
  cases b
  cases hc
  cases hb
  rfl

namespace OrderedCentralSplit

/-- The actual components are independently reparametrized with their
node and exterior positions among the ordered marks. -/
@[expose] def Same (s t : OrderedCentralSplit J port) : Prop :=
  SameOrderedDisc s.coreMarked t.coreMarked ∧ SameOrderedDisc s.beadMarked t.beadMarked

theorem same_iff_toZeroArm_eq (hJ : trineProductForm.Tames J) (s t : OrderedCentralSplit J port) :
    s.Same t ↔ s.toZeroArm hJ = t.toZeroArm hJ := by
  rw [Same, sameOrderedDisc_iff_classOrbit_eq, sameOrderedDisc_iff_classOrbit_eq]
  change (coreClassOrbit s.core = coreClassOrbit t.core ∧
    beadClassOrbit (s.bead hJ) = beadClassOrbit (t.bead hJ)) ↔ s.toZeroArm hJ = t.toZeroArm hJ
  constructor
  · rintro ⟨hc, hb⟩
    exact zeroArm_ext (coreClassOrbit_injective hc) (beadClassOrbit_injective hb)
  · intro h
    exact ⟨congrArg (coreClassOrbit ∘ ZeroArmIncidence.core) h,
      congrArg (beadClassOrbit ∘ ZeroArmIncidence.bead) h⟩

/-- The quotient on raw ordered central splits uses the componentwise
marked conformal relation. -/
def setoid (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (port : Fin 3) :
    Setoid (OrderedCentralSplit J port) where
  r := Same
  iseqv := by
    refine ⟨fun a ↦ ?_, fun {a b} h ↦ ?_, fun {a b c} hab hbc ↦ ?_⟩
    · exact ⟨(sameOrderedDisc_iff_classOrbit_eq _ _).mpr rfl,
        (sameOrderedDisc_iff_classOrbit_eq _ _).mpr rfl⟩
    · exact ⟨(sameOrderedDisc_iff_classOrbit_eq _ _).mpr
          ((sameOrderedDisc_iff_classOrbit_eq _ _).mp h.1).symm,
        (sameOrderedDisc_iff_classOrbit_eq _ _).mpr
          ((sameOrderedDisc_iff_classOrbit_eq _ _).mp h.2).symm⟩
    · exact ⟨(sameOrderedDisc_iff_classOrbit_eq _ _).mpr
          (((sameOrderedDisc_iff_classOrbit_eq _ _).mp hab.1).trans
            ((sameOrderedDisc_iff_classOrbit_eq _ _).mp hbc.1)),
        (sameOrderedDisc_iff_classOrbit_eq _ _).mpr
          (((sameOrderedDisc_iff_classOrbit_eq _ _).mp hab.2).trans
            ((sameOrderedDisc_iff_classOrbit_eq _ _).mp hbc.2))⟩

end OrderedCentralSplit

private def orderedOrbit {k : ℕ} (u : DiscMap) (marks : Fin k ↪ discBoundary) :
    Σ C : Λ, DiscModuli (L := triangle) J k C :=
  classOrbit (⟨u, rfl, marks⟩ : MarkedDisc (L := triangle) J k u.val.relClass)

private theorem orderedOrbit_eq_classOrbit {k : ℕ} {B : Λ} (u : MarkedDisc (L := triangle) J k B) :
    orderedOrbit u.map u.mark = classOrbit u := by
  obtain ⟨m, hm, marks⟩ := u
  subst B
  rfl

namespace ZeroArmIncidence

/-- Graft the actual marked representatives and recover the same
ordered zero-time incidence when the node is cut. -/
theorem exists_split_toZeroArm_eq (hJ : trineProductForm.Tames J)
    (a : ZeroArmIncidence J port) : ∃ s : OrderedCentralSplit J port, s.toZeroArm hJ = a := by
  obtain ⟨s, hc, hcm, hb, hbm⟩ := a.exists_splitRepresentative
  use s
  apply zeroArm_ext
  · apply coreClassOrbit_injective
    change orderedOrbit s.coreMap s.coreMarks = coreClassOrbit a.core
    rw [hc, hcm, orderedOrbit_eq_classOrbit]
    unfold classOrbit coreClassOrbit
    rw [a.core.representative_eq]
  · apply beadClassOrbit_injective
    change orderedOrbit s.beadMap s.beadMarks = beadClassOrbit a.bead
    rw [hb, hbm, orderedOrbit_eq_classOrbit]
    unfold classOrbit beadClassOrbit
    rw [a.bead.representative_eq]

end ZeroArmIncidence

namespace OrderedCentralSplit

/-- The ordered native two-component source up to marked conformal
changes is equivalent to the actual zero-time arm incidence. -/
def zeroArmEquiv (hJ : trineProductForm.Tames J) :
    Quotient (setoid J port) ≃ ZeroArmIncidence J port :=
  Equiv.ofBijective
    (Quotient.lift (fun s ↦ s.toZeroArm hJ) fun s t h ↦ (same_iff_toZeroArm_eq hJ s t).mp h)
    ⟨by
      intro u v
      refine Quotient.inductionOn₂ u v fun s t h ↦ ?_
      exact Quotient.sound ((same_iff_toZeroArm_eq hJ s t).mpr h),
      fun a ↦ by
        obtain ⟨s, hs⟩ := a.exists_split_toZeroArm_eq hJ
        exact ⟨Quotient.mk _ s, hs⟩⟩

theorem zeroArmEquiv_mk (hJ : trineProductForm.Tames J) (s : OrderedCentralSplit J port) :
    zeroArmEquiv hJ (Quotient.mk _ s) = s.toZeroArm hJ := by
  unfold zeroArmEquiv
  rfl

/-- In the Maslov-two sectors the retained triangle is necessarily a
constant ghost. The stable two-marked component uses the entire budget. -/
theorem core_constant_of_maslovTwo (hJ : trineProductForm.Tames J)
    (s : OrderedCentralSplit J port) (hμ : trineRelativeMaslov s.tree.relClass = 2) :
    ¬ s.coreMap.val.Nonconstant := by
  intro hCore
  have hc := triangleDisc_two_le_maslov hJ s.coreMap hCore
  have hb := triangleDisc_two_le_maslov hJ s.beadMap s.bead_nonconstant
  rw [← s.relClass_toZeroArm hJ] at hμ
  change trineRelativeMaslov (s.coreMap.val.relClass + s.beadMap.val.relClass) = 2 at hμ
  rw [map_add] at hμ
  let mc : ℤ := trineRelativeMaslov s.coreMap.val.relClass
  let mb : ℤ := trineRelativeMaslov s.beadMap.val.relClass
  change (2 : ℤ) ≤ mc at hc
  change (2 : ℤ) ≤ mb at hb
  change mc + mb = (2 : ℤ) at hμ
  omega

/-- A Maslov-four split with a nonconstant retained component has
two Maslov-two discs. Constant retained ghosts are allowed separately. -/
theorem component_maslovTwo_of_maslovFour_of_nonconstant (hJ : trineProductForm.Tames J)
    (s : OrderedCentralSplit J port) (hμ : trineRelativeMaslov s.tree.relClass = 4)
    (hCore : s.coreMap.val.Nonconstant) :
    trineRelativeMaslov s.coreMap.val.relClass = 2 ∧
      trineRelativeMaslov s.beadMap.val.relClass = 2 := by
  have hc := triangleDisc_two_le_maslov hJ s.coreMap hCore
  have hb := triangleDisc_two_le_maslov hJ s.beadMap s.bead_nonconstant
  rw [← s.relClass_toZeroArm hJ] at hμ
  change trineRelativeMaslov (s.coreMap.val.relClass + s.beadMap.val.relClass) = 4 at hμ
  rw [map_add] at hμ
  let mc : ℤ := trineRelativeMaslov s.coreMap.val.relClass
  let mb : ℤ := trineRelativeMaslov s.beadMap.val.relClass
  change (2 : ℤ) ≤ mc at hc
  change (2 : ℤ) ≤ mb at hb
  change mc + mb = (4 : ℤ) at hμ
  change mc = (2 : ℤ) ∧ mb = (2 : ℤ)
  omega

end OrderedCentralSplit

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
