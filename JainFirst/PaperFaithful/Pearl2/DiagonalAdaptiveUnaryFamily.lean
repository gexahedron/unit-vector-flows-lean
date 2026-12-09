module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTrine
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryWitnessTransport

/-! The actual complete-flow unary selector for the explicit adapted datum. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryStrings MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k

/-- Every finite ordered list of genuine positive discs and attached arcs,
all using the explicitly specified smooth trine field. -/
structure String (i z : Fin 4) (n : ℕ) where
  disc : Fin (n + 1) → MarkedOrbit
  duration : Fin n → Ioi (0 : ℝ)
  attachment : ∀ j, Φ (duration j).val ((disc j.castSucc).eval 1) = (disc j.succ).eval 0
  output : BackwardEdge trineAdaptiveField ((disc 0).eval 0) (p z)
  input : ForwardEdge trineAdaptiveField ((disc (Fin.last n)).eval 1) (p i)

namespace String

variable {i z : Fin 4} {n : ℕ}

@[expose] def relClass (a : String i z n) : IntegralTrineRelativeSecondHomology :=
  ∑ j, (a.disc j).relClass

def discs (a : String i z n) : List TrineDisc :=
  List.ofFn (fun j ↦ (a.disc j).representative.map)

theorem relClass_eq_discs (a : String i z n) :
    a.relClass = ∑ j : Fin a.discs.length, (a.discs.get j).val.relClass := by
  have h : (∑ j : Fin a.discs.length, (a.discs.get j).val.relClass) =
      (a.discs.map fun u ↦ u.val.relClass).sum := by
    simp only [List.get_eq_getElem]
    exact Fin.sum_univ_fun_getElem a.discs (fun u : TrineDisc ↦ u.val.relClass)
  rw [h]
  simp only [discs, List.map_ofFn, List.sum_ofFn, relClass]
  apply Finset.sum_congr rfl
  intro j _
  exact (a.disc j).representative.class_eq.symm

def expectedDimension (a : String i z n) : ℤ :=
  (∑ j, (2 + trineRelativeMaslov (a.disc j).relClass)) + n - 3 * (n : ℤ)
    - (3 - (manifoldMorseIndex 𝕀 trineShearMorseFunction (p z) : ℤ))
    - (manifoldMorseIndex 𝕀 trineShearMorseFunction (p i) : ℤ)

theorem expectedDimension_eq (a : String i z n) :
    a.expectedDimension = (z.val : ℤ) + trineRelativeMaslov a.relClass - i.val - 1 := by
  rw [expectedDimension, trineShearMorsePoint_index, trineShearMorsePoint_index, relClass, map_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem two_mul_length_le_maslov (a : String i z n) :
    2 * ((n + 1 : ℕ) : ℤ) ≤ trineRelativeMaslov a.relClass := by
  rw [relClass, map_sum]
  have h : (∑ _ : Fin (n + 1), (2 : ℤ)) ≤ ∑ j : Fin (n + 1),
      trineRelativeMaslov (a.disc j).relClass :=
    Finset.sum_le_sum (fun j _ ↦ (a.disc j).two_le_maslov)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using h

theorem eq_of_discs_durations (a b : String i z n)
    (hd : a.disc = b.disc) (ht : a.duration = b.duration) : a = b := by
  obtain ⟨ad, atime, ha, ao, ai⟩ := a
  obtain ⟨bd, btime, hb, bo, bi⟩ := b
  cases hd
  cases ht
  rw [HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Iic ao bo,
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Ici ai bi]

/-- At zero internal edges only the physical ordered marked disc and the two outer rays remain. -/
def singleEquiv (i z : Fin 4) : String i z 0 ≃ RoundUnary.SingleFor trineAdaptiveField i z where
  toFun a := ⟨a.disc 0, a.output, a.input⟩
  invFun a := ⟨fun _ ↦ a.disc, Fin.elim0, fun j ↦ j.elim0, a.output, a.input⟩
  left_inv a := by
    apply eq_of_discs_durations
    · funext j
      change Fin 1 at j
      rw [Fin.eq_zero j]
    · exact funext fun j ↦ j.elim0
  right_inv a := by cases a; rfl

theorem singleEquiv_class (a : String i z 0) : (singleEquiv i z a).disc.relClass = a.relClass := by
  rw [relClass, Fin.sum_univ_one]
  rfl

end String

abbrev RigidFibre (i z : Fin 4) := Σ n : ℕ, {a : String i z n // a.expectedDimension = 0}

theorem two_disc_rigid_components (a : String 3 0 1) (ha : a.expectedDimension = 0) (k : Fin 2) :
    trineRelativeMaslov (a.disc k).relClass = 2 := by
  rw [String.expectedDimension_eq, String.relClass, map_sum, Fin.sum_univ_two] at ha
  have h0 := (a.disc 0).two_le_maslov
  have h1 := (a.disc 1).two_le_maslov
  fin_cases k <;> norm_num at ha ⊢ <;> linarith only [ha, h0, h1]

private def singleMaslovToRigid (i z : Fin 4) (h : i.val = z.val + 1)
    (a : {a : String i z 0 // trineRelativeMaslov a.relClass = 2}) : RigidFibre i z :=
  ⟨0, a.val, by
    have hz : (i.val : ℤ) = (z.val : ℤ) + 1 := by exact_mod_cast h
    rw [String.expectedDimension_eq, a.property]
    linarith only [hz]⟩

private theorem singleMaslovToRigid_bijective (i z : Fin 4) (h : i.val = z.val + 1) :
    Bijective (singleMaslovToRigid i z h) := by
  have hz : (i.val : ℤ) = (z.val : ℤ) + 1 := by exact_mod_cast h
  constructor
  · intro a b he
    have hd := eq_of_heq ((Sigma.ext_iff.mp he).2)
    exact Subtype.ext (congrArg (fun c : {u : String i z 0 // u.expectedDimension = 0} ↦ c.val) hd)
  · rintro ⟨n, a, ha⟩
    have hd := a.expectedDimension_eq
    rw [ha] at hd
    have hμ : trineRelativeMaslov a.relClass = 2 := by linarith only [hd, hz]
    have hN := a.two_mul_length_le_maslov
    rw [hμ] at hN
    have hn : n = 0 := by omega
    subst n
    exact ⟨⟨a, hμ⟩, rfl⟩

private def rigidAdjacentToSingle (i z : Fin 4) (h : i.val = z.val + 1) :
    RigidFibre i z ≃ {a : RoundUnary.SingleFor trineAdaptiveField i z // trineRelativeMaslov a.disc.relClass = 2} :=
  (Equiv.ofBijective (singleMaslovToRigid i z h) (singleMaslovToRigid_bijective i z h)).symm.trans
    ((String.singleEquiv i z).subtypeEquiv fun a ↦ by rw [String.singleEquiv_class])

/-- All three adjacent actual full positive unary slots carry the original
literal disc orbits and classes, with the actual new half-ray solutions. -/
def rigidAdjacentEquiv (i z : Fin 4) (h : i.val = z.val + 1) :
    RigidFibre i z ≃ RoundUnary.RigidFibre i z :=
  (rigidAdjacentToSingle i z h).trans (trineAdaptiveMaslovTwoEquiv i z h)

theorem rigidAdjacentEquiv_class (i z : Fin 4) (h : i.val = z.val + 1) (a : RigidFibre i z) :
    (rigidAdjacentEquiv i z h a).2.val.relClass = a.2.val.relClass := by
  unfold rigidAdjacentEquiv
  rw [Equiv.trans_apply, trineAdaptiveMaslovTwoEquiv_class]
  obtain ⟨b, rfl⟩ := (singleMaslovToRigid_bijective i z h).2 a
  simp only [rigidAdjacentToSingle, Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply,
    Equiv.subtypeEquiv_apply]
  exact String.singleEquiv_class b.val

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
