module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryFirstIncidenceLimits
public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import JainFirst.PaperFaithful.Pearl2.Positivity
public import JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.Disc

/-! All the ordinary unbroken unary strings for one actual Morse
conjugate and one actual tame target structure. Positive branches
carry ordered marked disc orbits, literal intervening flow times, and
both pinned half-rays. The zero branch is the complete Morse slice. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open MorseCarriers
open Pearl (MapFamily)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Λ" => IntegralTrineRelativeSecondHomology

/-- An actual nonzero relative class and its ordered two-marked conformal orbit. -/
structure Bead (J : SmoothAlmostComplexStructure triangleModel TrineProduct) where
  relClass : Λ
  orbit : DiscModuli (L := triangle) J 2 relClass
  nonzero : relClass ≠ 0

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct} (d : ProjectiveDiffeomorph)

namespace Bead

def eval (u : Bead J) (m : Fin 2) : TrineLevel := DiscModuli.eval m u.orbit

def representative (u : Bead J) : MarkedDisc (L := triangle) J 2 u.relClass :=
  (Quotient.exists_rep u.orbit).choose

theorem representative_eq (u : Bead J) : Quotient.mk _ u.representative = u.orbit :=
  (Quotient.exists_rep u.orbit).choose_spec

theorem representative_nonconstant (u : Bead J) : u.representative.map.val.Nonconstant := by
  by_contra h
  exact u.nonzero (u.representative.class_eq.symm.trans
    (V4.disc_relClass_eq_zero_of_not_nonconstant _ h))

end Bead

/-- An unbroken positive ordinary pearl string with the stated number of
internal edges, whose physical flow is the fixed complete Morse flow. -/
structure String (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) (i z : Fin 4) (n : ℕ) where
  bead : Fin (n + 1) → Bead J
  duration : Fin n → Ioi (0 : ℝ)
  attachment : ∀ j, (cupInputField_adapted d).flow (duration j).val ((bead j.castSucc).eval 1) =
    (bead j.succ).eval 0
  output : BackwardEdge (cupInputField d) ((bead 0).eval 0) (cupInputPoint d z)
  input : ForwardEdge (cupInputField d) ((bead (Fin.last n)).eval 1) (cupInputPoint d i)

namespace String

variable {d} {i z : Fin 4} {n : ℕ}

/-- The class attached to the whole actual string, before specialization. -/
def relClass (a : String J d i z n) : Λ := ∑ j, (a.bead j).relClass

theorem eq_of_beads_durations (a b : String J d i z n)
    (hbead : a.bead = b.bead) (ht : a.duration = b.duration) : a = b := by
  obtain ⟨ab, atime, ha, ao, ai⟩ := a
  obtain ⟨bb, btime, hb, bo, bi⟩ := b
  change ab = bb at hbead
  change atime = btime at ht
  subst bb btime
  rw [HalfTrajectory.eq_of_same_node (cupInputField_adapted d) isPreconnected_Iic ao bo,
    HalfTrajectory.eq_of_same_node (cupInputField_adapted d) isPreconnected_Ici ai bi]

theorem two_mul_length_le_maslov (hJ : trineProductForm.Tames J) (a : String J d i z n) :
    2 * ((n + 1 : ℕ) : ℤ) ≤ trineRelativeMaslov a.relClass := by
  have h (j : Fin (n + 1)) : (2 : ℤ) ≤ trineRelativeMaslov (a.bead j).relClass := by
    rw [← (a.bead j).representative.class_eq]
    exact triangleDisc_two_le_maslov hJ _ (a.bead j).representative_nonconstant
  unfold relClass
  rw [map_sum]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)

/-- Maslov two eliminates all internal edges in the actual string. -/
theorem length_eq_of_maslovTwo (hJ : trineProductForm.Tames J) (a : String J d i z n)
    (hμ : trineRelativeMaslov a.relClass = 2) : n = 0 := by
  have h := a.two_mul_length_le_maslov hJ
  rw [hμ] at h
  omega

end String

/-- Expected-zero positive strings in the ordinary cohomological grading. -/
abbrev PositiveFibre (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) (i z : Fin 4) :=
  Σ n : ℕ, {a : String J d i z n // (z.val : ℤ) + trineRelativeMaslov a.relClass = i.val + 1}

/-- The actual pure Morse portion of the ordinary unary moduli. -/
abbrev PureFibre (d : ProjectiveDiffeomorph) (i z : Fin 4) :=
  Subtype (fun _ : (cupInputField_adapted d).morseTrajectorySlice (cupInputPoint d z) (cupInputPoint d i) ↦
    i.val + 1 = z.val)

/-- A single literal ordinary unary family to use in the three-model
pearl construction. Finiteness and mixed boundary identities remain
properties of the chosen data. -/
@[expose] def ordinaryUnaryFamily (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) : MapFamily (Fin 4) (Fin 4) Λ where
  moduli i z := PureFibre d i z ⊕ PositiveFibre J d i z
  relClass _ _ := Sum.elim (fun _ ↦ 0) (fun a ↦ a.2.val.relClass)

theorem ordinaryUnary_index (hJ : trineProductForm.Tames J) (i z : Fin 4)
    (u : (ordinaryUnaryFamily J d).moduli i z) :
    0 ≤ trineRelativeMaslov ((ordinaryUnaryFamily J d).relClass i z u) ∧
      (z.val : ℤ) + trineRelativeMaslov ((ordinaryUnaryFamily J d).relClass i z u) = i.val + 1 := by
  cases u with
  | inl a =>
    change 0 ≤ trineRelativeMaslov 0 ∧ (z.val : ℤ) + trineRelativeMaslov 0 = i.val + 1
    rw [map_zero, add_zero]
    exact ⟨le_rfl, by exact_mod_cast a.property.symm⟩
  | inr a =>
    have hμ := a.2.val.two_mul_length_le_maslov hJ
    have hn : (0 : ℤ) ≤ 2 * ((a.1 + 1 : ℕ) : ℤ) := by positivity
    exact ⟨hn.trans hμ, a.2.property⟩

theorem ordinaryUnary_positive (hJ : trineProductForm.Tames J) (i z : Fin 4)
    (u : (ordinaryUnaryFamily J d).moduli i z) :
    (ordinaryUnaryFamily J d).relClass i z u = 0 ∨
      0 < trineRelativeMaslov ((ordinaryUnaryFamily J d).relClass i z u) := by
  cases u with
  | inl _ => exact Or.inl rfl
  | inr a =>
    have hμ := a.2.val.two_mul_length_le_maslov hJ
    have hp : (0 : ℤ) < 2 * ((a.1 + 1 : ℕ) : ℤ) := by positivity
    exact Or.inr (hp.trans_le hμ)

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
