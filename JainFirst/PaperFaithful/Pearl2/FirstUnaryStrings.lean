module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.Floer.Disc
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry

/-!
# All unbroken strings in the first Maslov-two trine fibre

The native unbroken unary source is the string of two-marked disc orbits and
positive intervening flow times of Biran–Cornea (97), with the two actual
outer gradient rays stored explicitly. All string lengths and all nonzero
component classes are permitted before the total Maslov index is imposed.
At total index two the entire string reduces to the one-disc quotient.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings

open MorseCarriers FirstUnaryCarrier

set_option backward.isDefEq.respectTransparency false

/-- The actual ordered two-marked component quotient in any nonzero integral class. -/
abbrev MarkedOrbit :=
  {q : Σ B : IntegralTrineRelativeSecondHomology,
    DiscModuli (L := triangle) triangleProductStructure 2 B // q.1 ≠ 0}

namespace MarkedOrbit

/-- Integral class of the marked disc orbit. -/
@[expose] def relClass (q : MarkedOrbit) : IntegralTrineRelativeSecondHomology := q.val.1

/-- Evaluation of its literal marked map at the indicated boundary point. -/
@[expose] def eval (q : MarkedOrbit) (m : Fin 2) : TrineLevel :=
  DiscModuli.eval m q.val.2

/-- An actual representative of the marked component orbit. -/
def representative (q : MarkedOrbit) : TwoMarkedDisc q.relClass :=
  (Quotient.exists_rep q.val.2).choose

theorem representative_quotient (q : MarkedOrbit) :
    Quotient.mk _ q.representative = q.val.2 :=
  (Quotient.exists_rep q.val.2).choose_spec

/-- The chosen representative has the same two physical evaluations. -/
theorem representative_eval (q : MarkedOrbit) (m : Fin 2) :
    markedEval q.representative m = q.eval m :=
  congrArg (DiscModuli.eval m) q.representative_quotient

/-- Every component of the unbroken source costs at least two Maslov units. -/
theorem two_le_maslov (q : MarkedOrbit) : 2 ≤ trineRelativeMaslov q.relClass := by
  have hnc : q.representative.map.val.Nonconstant := by
    by_contra h
    exact q.property (q.representative.class_eq.symm.trans
      (Floer.V4.disc_relClass_eq_zero_of_not_nonconstant _ h))
  rw [← q.representative.class_eq]
  exact triangleDisc_two_le_maslov triangleProductStructure_tames q.representative.map hnc

end MarkedOrbit

/-- An unbroken string with `n` intermediate edges and `n + 1` actual disc orbits.
The cohomological output is at the beginning of the descending string. -/
structure PearlString (n : ℕ) where
  disc : Fin (n + 1) → MarkedOrbit
  duration : Fin n → Ioi (0 : ℝ)
  attachment : ∀ j, trineShearMorseField_adapted.flow (duration j).val ((disc j.castSucc).eval 1) =
    (disc j.succ).eval 0
  output : BackwardEdge trineShearMorseField ((disc 0).eval 0) (trineShearMorsePoint 0)
  input : ForwardEdge trineShearMorseField ((disc (Fin.last n)).eval 1) (trineShearMorsePoint 1)

namespace PearlString

variable {n : ℕ}

/-- The total class is the sum of the actual disc classes, before weighting. -/
@[expose] def relClass (u : PearlString n) : IntegralTrineRelativeSecondHomology :=
  ∑ j, (u.disc j).relClass

theorem relClass_eq_component_sum (u : PearlString n) :
    u.relClass = ∑ j : Fin (n + 1), (u.disc j).representative.map.val.relClass := by
  apply Finset.sum_congr rfl
  intro j _
  exact (u.disc j).representative.class_eq.symm

/-- The intermediate gradient arc is the actual flow for the given time duration. -/
@[expose] def intermediateCurve (u : PearlString n) (j : Fin n) (t : ℝ) : TrineLevel :=
  trineShearMorseField_adapted.flow t ((u.disc j.castSucc).eval 1)

theorem intermediateCurve_integral (u : PearlString n) (j : Fin n) :
    IsMIntegralCurveOn (u.intermediateCurve j) trineShearMorseField
      (Icc 0 (u.duration j).val) :=
  (trineShearMorseField_adapted.isMIntegralCurve_flow _).isMIntegralCurveOn _

theorem intermediateCurve_zero (u : PearlString n) (j : Fin n) :
    u.intermediateCurve j 0 = (u.disc j.castSucc).eval 1 :=
  trineShearMorseField_adapted.flow.map_zero_apply _

theorem intermediateCurve_duration (u : PearlString n) (j : Fin n) :
    u.intermediateCurve j (u.duration j).val = (u.disc j.succ).eval 0 := u.attachment j

/-- With the actual disc orbits and time durations fixed, the two entire outer rays are unique. -/
theorem eq_of_discs_durations (a b : PearlString n)
    (hd : a.disc = b.disc) (ht : a.duration = b.duration) : a = b := by
  obtain ⟨ad, atime, ha, ao, ai⟩ := a
  obtain ⟨bd, btime, hb, bo, bi⟩ := b
  change ad = bd at hd
  change atime = btime at ht
  subst bd
  subst btime
  rw [HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Iic ao bo,
    HalfTrajectory.eq_of_same_node trineShearMorseField_adapted isPreconnected_Ici ai bi]

/-- The individual Maslov bounds force the complete unbroken string to contain one disc. -/
theorem intermediate_count_eq_zero (u : PearlString n) (h : trineRelativeMaslov u.relClass = 2) :
    n = 0 := by
  have hsum : (∑ j : Fin (n + 1), trineRelativeMaslov (u.disc j).relClass) = 2 := by
    simpa only [relClass, map_sum] using h
  have hle : (∑ _ : Fin (n + 1), (2 : ℤ)) ≤
      ∑ j : Fin (n + 1), trineRelativeMaslov (u.disc j).relClass :=
    Finset.sum_le_sum fun j _ ↦ (u.disc j).two_le_maslov
  rw [hsum] at hle
  have hle' : ((n + 1 : ℕ) : ℤ) * 2 ≤ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
  omega

end PearlString

/-- The entire first-entry unbroken positive fibre, with the indicated Maslov index. -/
abbrev Fibre := Σ n : ℕ, {u : PearlString n // trineRelativeMaslov u.relClass = 2}

abbrev SingleFibre := {u : PearlString 0 // trineRelativeMaslov u.relClass = 2}

/-- Exhaustive length reduction on the string carrier itself. -/
def singleLengthEquiv : Fibre ≃ SingleFibre :=
  (Equiv.ofBijective (fun u : SingleFibre ↦ (⟨0, u⟩ : Fibre)) ⟨by
    intro a b h
    exact eq_of_heq (Sigma.ext_iff.mp h).2,
    by
      rintro ⟨n, u⟩
      have hn := u.val.intermediate_count_eq_zero u.property
      subst n
      exact ⟨u, rfl⟩⟩).symm

theorem singleLengthEquiv_relClass (u : Fibre) :
    (singleLengthEquiv u).val.relClass = u.2.val.relClass :=
  congrArg (fun c : Fibre ↦ c.2.val.relClass) (singleLengthEquiv.symm_apply_apply u)

private def orbitOfRaw {B : IntegralTrineRelativeSecondHomology}
    (hB : trineRelativeMaslov B = 2) (a : Raw B) : MarkedOrbit :=
  ⟨⟨B, Quotient.mk _ a.disc⟩, by
    intro h
    change B = 0 at h
    rw [h, map_zero] at hB
    norm_num at hB⟩

private def stringOfRaw {B : IntegralTrineRelativeSecondHomology}
    (hB : trineRelativeMaslov B = 2) (a : Raw B) : PearlString 0 where
  disc _ := orbitOfRaw hB a
  duration := Fin.elim0
  attachment j := Fin.elim0 j
  output := a.output
  input := a.input

private def singleOfRaw {B : IntegralTrineRelativeSecondHomology}
    (hB : trineRelativeMaslov B = 2) (a : Raw B) : SingleFibre :=
  ⟨stringOfRaw hB a, by
    change trineRelativeMaslov (∑ _ : Fin 1, B) = 2
    rw [Fin.sum_univ_one]
    exact hB⟩

/-- Insert the actual marked-disc orbit and its two actual rays in the unbroken string. -/
def singleFromRaw (u : AllMaslovTwoFibre) : SingleFibre :=
  Quotient.lift (singleOfRaw u.1.property) (by
    intro a b h
    apply Subtype.ext
    apply PearlString.eq_of_discs_durations
    · funext j
      apply Subtype.ext
      exact Sigma.ext rfl (heq_of_eq (Quotient.sound (show a.disc.Reparametrized b.disc from h)))
    · rfl) u.2

theorem singleFromRaw_relClass (u : AllMaslovTwoFibre) :
    (singleFromRaw u).val.relClass = u.1.val := by
  obtain ⟨B, q⟩ := u
  refine Quotient.inductionOn q ?_
  intro a
  change (∑ _ : Fin 1, B.val) = B.val
  rw [Fin.sum_univ_one]

private theorem singleFromRaw_injective : Injective singleFromRaw := by
  rintro ⟨B, a⟩ ⟨C, b⟩ h
  have hh : B = C := by
    apply Subtype.ext
    exact (singleFromRaw_relClass ⟨B, a⟩).symm.trans
      ((congrArg (fun u : SingleFibre ↦ u.val.relClass) h).trans
        (singleFromRaw_relClass ⟨C, b⟩))
  subst C
  apply congrArg (Sigma.mk B)
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  have he := congrArg (fun u : SingleFibre ↦ (u.val.disc 0).val) h
  apply Quotient.sound
  change x.disc.Reparametrized y.disc
  exact Quotient.exact (eq_of_heq (Sigma.ext_iff.mp he).2)

/-- Read the sole actual disc representative and transport both original ray maps
to its marked evaluations. -/
def rawFromSingle (u : SingleFibre) : AllMaslovTwoFibre := by
  let q := u.val.disc 0
  have hclass : u.val.relClass = q.relClass := by
    change (∑ j : Fin 1, (u.val.disc j).relClass) = q.relClass
    rw [Fin.sum_univ_one]
  have hB : trineRelativeMaslov q.relClass = 2 := hclass ▸ u.property
  let a : Raw q.relClass :=
    ⟨q.representative, (q.representative_eval 0).symm ▸ u.val.output,
      (q.representative_eval 1).symm ▸ u.val.input⟩
  exact ⟨⟨q.relClass, hB⟩, Quotient.mk _ a⟩

theorem singleFromRaw_rawFromSingle (u : SingleFibre) : singleFromRaw (rawFromSingle u) = u := by
  apply Subtype.ext
  apply PearlString.eq_of_discs_durations
  · funext j
    have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst j
    apply Subtype.ext
    exact Sigma.ext rfl (heq_of_eq (u.val.disc 0).representative_quotient)
  · funext j
    exact Fin.elim0 j

/-- The full Maslov-two unbroken string is exactly the actual one-disc reparametrization quotient. -/
def equivRaw : Fibre ≃ AllMaslovTwoFibre :=
  singleLengthEquiv.trans ⟨rawFromSingle, singleFromRaw, singleFromRaw_rawFromSingle,
    fun u ↦ singleFromRaw_injective (singleFromRaw_rawFromSingle (singleFromRaw u))⟩

theorem equivRaw_relClass (u : Fibre) : u.2.val.relClass = (equivRaw u).1.val := by
  have he := singleFromRaw_relClass (equivRaw u)
  have hs : singleFromRaw (equivRaw u) = singleLengthEquiv u :=
    singleFromRaw_rawFromSingle (singleLengthEquiv u)
  rw [hs] at he
  exact (singleLengthEquiv_relClass u).symm.trans he

/-- The required first-entry comparison for the entire unbroken source string. -/
def equivIncidence : Fibre ≃ Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i :=
  equivRaw.trans allMaslovTwoEquivIncidence

theorem equivIncidence_relClass (u : Fibre) :
    u.2.val.relClass = trineDiagonalBasis (equivIncidence u).1 :=
  (equivRaw_relClass u).trans (allMaslovTwoEquivIncidence_class (equivRaw u))

/-- The complete unbroken first-entry carrier has exactly three configurations. -/
theorem card_fibre : Nat.card Fibre = 3 :=
  (Nat.card_congr (equivRaw.trans allMaslovTwoEquiv)).trans FirstUnaryCarrier.card_fibre

end JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
