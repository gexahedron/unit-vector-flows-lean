module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-!
# The standard product complex structure with actual unary pearl strings

These are the unbroken ordered two-marked disc orbits, positive internal
times and actual exterior rays of the fixed trine Morse field. The
degree-zero selection is the source's formal dimension calculation on
those concrete carriers. The nonunary operations are explicit parameters.
-/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped BigOperators Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.RoundUnary

open FirstUnaryOperationSelection FirstUnaryStrings MorseCarriers
open Pearl (OperationFamily)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p" k => trineShearMorsePoint k

/-- The fixed shear's actual nonempty unbroken positive unary strings. -/
structure String (i z : Fin 4) (n : ℕ) where
  disc : Fin (n + 1) → MarkedOrbit
  duration : Fin n → Ioi (0 : ℝ)
  attachment : ∀ j, Φ (duration j).val ((disc j.castSucc).eval 1) = (disc j.succ).eval 0
  output : BackwardEdge trineShearMorseField ((disc 0).eval 0) (p z)
  input : ForwardEdge trineShearMorseField ((disc (Fin.last n)).eval 1) (p i)

namespace String

variable {i z : Fin 4} {n : ℕ}

/-- The sum of the integral classes of the actual ordered disc orbits. -/
@[expose] def relClass (a : String i z n) : IntegralTrineRelativeSecondHomology :=
  ∑ j, (a.disc j).relClass

/-- Actual representatives in the order in which they occur along the string. -/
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

/-- Each actual positive component contributes at least two Maslov units. -/
theorem two_mul_length_le_maslov (a : String i z n) :
    2 * ((n + 1 : ℕ) : ℤ) ≤ trineRelativeMaslov a.relClass := by
  rw [relClass, map_sum]
  have h : (∑ _ : Fin (n + 1), (2 : ℤ)) ≤ ∑ j : Fin (n + 1),
      trineRelativeMaslov (a.disc j).relClass :=
    Finset.sum_le_sum (fun j _ ↦ (a.disc j).two_le_maslov)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using h

theorem two_le_maslov (a : String i z n) : 2 ≤ trineRelativeMaslov a.relClass :=
  (by omega : (2 : ℤ) ≤ 2 * ((n + 1 : ℕ) : ℤ)).trans a.two_mul_length_le_maslov

/-- Total Maslov index two leaves one literal disc and no internal arc. -/
theorem internal_count_eq_zero (a : String i z n) (hμ : trineRelativeMaslov a.relClass = 2) :
    n = 0 := by
  have h := a.two_mul_length_le_maslov
  rw [hμ] at h
  omega

/-- The formal index counts the two-marked disc dimensions, one time and
one diagonal matching for every internal arc, and the two exterior
Morse incidence codimensions. -/
def expectedDimension (a : String i z n) : ℤ :=
  (∑ j, (2 + trineRelativeMaslov (a.disc j).relClass)) + n - 3 * (n : ℤ)
    - (3 - (manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction (p z) : ℤ))
    - (manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction (p i) : ℤ)

theorem expectedDimension_eq (a : String i z n) :
    a.expectedDimension = (z.val : ℤ) + trineRelativeMaslov a.relClass - i.val - 1 := by
  rw [expectedDimension, trineShearMorsePoint_index, trineShearMorsePoint_index, relClass, map_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- All actual positive strings with input at the minimum have positive
formal dimension, independently of their length and output. -/
theorem expectedDimension_minimum_pos (a : String 0 z n) : 0 < a.expectedDimension := by
  rw [expectedDimension_eq]
  have h : 2 ≤ trineRelativeMaslov a.relClass := a.two_le_maslov
  have hz : 0 ≤ (z.val : ℤ) := by positivity
  change 0 < (z.val : ℤ) + trineRelativeMaslov a.relClass - 0 - 1
  linarith only [h, hz]

def firstEquiv (n : ℕ) : String 1 0 n ≃ PearlString n where
  toFun a := ⟨a.disc, a.duration, a.attachment, a.output, a.input⟩
  invFun a := ⟨a.disc, a.duration, a.attachment, a.output, a.input⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

end String

/-- The actual positive unary configurations in the paper's rigid
degree, without choosing an additional quotient or perturbation. -/
abbrev RigidFibre (i z : Fin 4) := Σ n : ℕ, {a : String i z n // a.expectedDimension = 0}

instance rigidFibre_minimum_empty (z : Fin 4) : IsEmpty (RigidFibre 0 z) :=
  ⟨fun a ↦ (a.2.val.expectedDimension_minimum_pos.ne') a.2.property⟩

/-- In the first slot the same degree condition is exactly total
Maslov index two, with identical discs and actual outer rays. -/
def rigidFirstEquiv : RigidFibre 1 0 ≃ FirstUnaryStrings.Fibre :=
  Equiv.sigmaCongrRight fun n ↦ (String.firstEquiv n).subtypeEquiv fun a ↦ by
    rw [String.expectedDimension_eq]
    change (0 : ℤ) + trineRelativeMaslov a.relClass - 1 - 1 = 0 ↔
      trineRelativeMaslov a.relClass = 2
    constructor <;> intro h <;> linarith only [h]

/-- Insert all the actual positive unary slots while keeping the other
arities as the chosen geometric complement. -/
@[expose] def withRoundUnary (D : Family) : Family where
  moduli
    | 0, x, z => D.moduli 0 x z
    | 1, x, z => RigidFibre (x 0) z
    | n + 2, x, z => D.moduli (n + 2) x z
  relClass
    | 0, x, z, a => D.relClass 0 x z a
    | 1, _, _, a => a.2.val.relClass
    | n + 2, x, z, a => D.relClass (n + 2) x z a

def withRoundUnaryDiscs (D : Family) (d : ∀ n x z, D.moduli n x z → List TrineDisc) :
    ∀ n x z, (withRoundUnary D).moduli n x z → List TrineDisc
  | 0, x, z, a => d 0 x z a
  | 1, _, _, a => a.2.val.discs
  | n + 2, x, z, a => d (n + 2) x z a

theorem unary_discClassAccounting (D : Family) (d : ∀ n x z, D.moduli n x z → List TrineDisc)
    (x : Fin 1 → Fin 4) (z : Fin 4) (a : (withRoundUnary D).moduli 1 x z) :
    (withRoundUnary D).relClass 1 x z a =
      ∑ j : Fin (withRoundUnaryDiscs D d 1 x z a).length,
        ((withRoundUnaryDiscs D d 1 x z a).get j).val.relClass :=
  a.2.val.relClass_eq_discs

theorem unary_rigidIndex (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4)
    (a : (withRoundUnary D).moduli 1 x z) :
    0 ≤ trineRelativeMaslov ((withRoundUnary D).relClass 1 x z a) ∧
      (z.val : ℤ) + trineRelativeMaslov ((withRoundUnary D).relClass 1 x z a) =
        (x 0).val + 1 := by
  have hd := a.2.property
  rw [String.expectedDimension_eq] at hd
  change 0 ≤ trineRelativeMaslov a.2.val.relClass ∧
    (z.val : ℤ) + trineRelativeMaslov a.2.val.relClass = (x 0).val + 1
  exact ⟨(by norm_num : (0 : ℤ) ≤ 2).trans a.2.val.two_le_maslov, by linarith only [hd]⟩

end JainFirst.PaperFaithful.Pearl2.RoundUnary
