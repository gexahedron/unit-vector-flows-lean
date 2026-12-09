module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBinaryCore
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBinaryArms
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryPureY
public import JainFirst.PaperFaithful.Pearl.UnaryPearlComplex
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryBinaryArms
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry

/-! The actual ordered ordinary binary Y carries the same chosen fields
and two-marked disc orbits as the three unary families. The finite array
is cut by expected dimension. All relative classes are sums of actual
component classes before any character or Laurent specialization. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

open MorseCarriers OrdinaryMorse
open Pearl (MapFamily)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Λ" => IntegralTrineRelativeSecondHomology

/-- An actual unbroken binary configuration with the prescribed three field
labels and the fixed cyclic order on the central disc. -/
structure Config (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (D : Fin 3 → ProjectiveDiffeomorph) (a l r : Fin 3) (i j z : Fin 4) where
  core : Core J
  left : InputArm J (D l) i (core.eval 1)
  right : InputArm J (D r) j (core.eval 2)
  output : OutputArm J (D a) z (core.eval 0)

namespace Config

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
  {D : Fin 3 → ProjectiveDiffeomorph} {a l r : Fin 3} {i j z : Fin 4}

@[expose] def relClass (u : Config J D a l r i j z) : Λ :=
  u.core.relClass + u.left.relClass + u.right.relClass + u.output.relClass

/-- The number of nonconstant components includes the core precisely when its
actual relative class is nonzero. The same equivalence is proved for tame J. -/
@[expose] def nonconstantCount (u : Config J D a l r i j z) : ℕ := by
  classical
  exact (if u.core.relClass = 0 then 0 else 1) +
    u.left.beadCount + u.right.beadCount + u.output.beadCount

theorem two_mul_nonconstantCount_le_maslov (hJ : trineProductForm.Tames J)
    (u : Config J D a l r i j z) : 2 * (u.nonconstantCount : ℤ) ≤ trineRelativeMaslov u.relClass := by
  classical
  have hl := u.left.two_mul_beadCount_le_maslov hJ
  have hr := u.right.two_mul_beadCount_le_maslov hJ
  have ho := u.output.two_mul_beadCount_le_maslov hJ
  rw [relClass, map_add, map_add, map_add, nonconstantCount]
  by_cases hc : u.core.relClass = 0
  · simp only [hc, map_zero, ite_true, zero_add, Nat.cast_add, mul_add]
    exact add_le_add (add_le_add hl hr) ho
  · have hnc : u.core.representative.map.val.Nonconstant := by
      by_contra hh
      exact hc (u.core.representative.class_eq.symm.trans
        (V4.disc_relClass_eq_zero_of_not_nonconstant _ hh))
    have hcore : 2 ≤ trineRelativeMaslov u.core.relClass :=
      u.core.representative.class_eq ▸ triangleDisc_two_le_maslov hJ _ hnc
    simp only [hc, ite_false, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add (add_le_add (add_le_add hcore hl) hr) ho

theorem maslov_nonneg (hJ : trineProductForm.Tames J) (u : Config J D a l r i j z) :
    0 ≤ trineRelativeMaslov u.relClass := by
  exact (by positivity : (0 : ℤ) ≤ 2 * (u.nonconstantCount : ℤ)).trans
    (u.two_mul_nonconstantCount_le_maslov hJ)

theorem pure_of_class_zero (hJ : trineProductForm.Tames J) (u : Config J D a l r i j z)
    (hu : u.relClass = 0) : u.core.relClass = 0 ∧
      u.left.beadCount = 0 ∧ u.right.beadCount = 0 ∧ u.output.beadCount = 0 := by
  classical
  have hCount := u.two_mul_nonconstantCount_le_maslov hJ
  rw [hu, map_zero, nonconstantCount] at hCount
  have hc : u.core.relClass = 0 := by
    by_contra hn
    simp only [hn, ite_false, Nat.cast_add, Nat.cast_one] at hCount
    omega
  simp only [hc, ite_true, zero_add, Nat.cast_add] at hCount
  exact ⟨hc, by omega, by omega, by omega⟩

/-- A pure Morse configuration has the literal constant holomorphic centre
in the ordinary binary carrier. -/
@[expose] def ofPure (y : PureY D a l r i j z) : Config J D a l r i j z := by
  let c := Core.ofMap (y.centerDisc J)
  have hc (k : Fin 3) : c.eval k = y.node := (Core.ofMap_eval _ _).trans (y.centerDisc_eval _ _)
  exact ⟨c, .bare ((hc 1).symm ▸ y.left), .bare ((hc 2).symm ▸ y.right), .bare ((hc 0).symm ▸ y.output)⟩

@[simp] theorem ofPure_class_zero (y : PureY D a l r i j z) :
    (ofPure (J := J) y).relClass = 0 := by
  simp [ofPure, relClass, Core.ofMap_relClass, PureY.centerDisc_relClass_zero,
    InputArm.relClass, OutputArm.relClass]

theorem ofPure_eval (y : PureY D a l r i j z) (k : Fin 3) :
    (ofPure (J := J) y).core.eval k = y.node :=
  (Core.ofMap_eval _ _).trans (y.centerDisc_eval _ _)

private def toPure (hJ : trineProductForm.Tames J) (u : Config J D a l r i j z)
    (hu : u.relClass = 0) : PureY D a l r i j z := by
  obtain ⟨hC, hl, hr, ho⟩ := u.pure_of_class_zero hJ hu
  exact ⟨u.core.eval 0,
    (u.core.eval_eq_eval_of_class_zero hJ hC 1 0) ▸ u.left.bareEdge hl,
    (u.core.eval_eq_eval_of_class_zero hJ hC 2 0) ▸ u.right.bareEdge hr,
    u.output.bareEdge ho⟩

private theorem eq_of_core_of_bare (hJ : trineProductForm.Tames J) (u v : Config J D a l r i j z)
    (hu : u.relClass = 0) (hv : v.relClass = 0) (hc : u.core = v.core) : u = v := by
  obtain ⟨_, hul, hur, huo⟩ := u.pure_of_class_zero hJ hu
  obtain ⟨_, hvl, hvr, hvo⟩ := v.pure_of_class_zero hJ hv
  obtain ⟨c, al, ar, ao⟩ := u
  obtain ⟨e, bl, br, bo⟩ := v
  change c = e at hc
  subst e
  change al.beadCount = 0 at hul
  change ar.beadCount = 0 at hur
  change ao.beadCount = 0 at huo
  change bl.beadCount = 0 at hvl
  change br.beadCount = 0 at hvr
  change bo.beadCount = 0 at hvo
  rw [al.eq_bare hul, ar.eq_bare hur, ao.eq_bare huo, bl.eq_bare hvl, br.eq_bare hvr, bo.eq_bare hvo]
  rw [HalfTrajectory.eq_of_same_node (cupInputField_adapted (D l)) isPreconnected_Ici
    (al.bareEdge hul) (bl.bareEdge hvl),
    HalfTrajectory.eq_of_same_node (cupInputField_adapted (D r)) isPreconnected_Ici
      (ar.bareEdge hur) (br.bareEdge hvr),
    HalfTrajectory.eq_of_same_node (cupInputField_adapted (D a)) isPreconnected_Iic
      (ao.bareEdge huo) (bo.bareEdge hvo)]

private theorem ofPure_toPure (hJ : trineProductForm.Tames J) (u : Config J D a l r i j z)
    (hu : u.relClass = 0) : ofPure (u.toPure hJ hu) = u := by
  apply eq_of_core_of_bare hJ _ _ (ofPure_class_zero _) hu
  have hc : (ofPure (J := J) (u.toPure hJ hu)).core.relClass = 0 :=
    (pure_of_class_zero hJ _ (ofPure_class_zero _)).1
  apply Core.eq_of_class_zero_of_eval_zero_eq hJ _ _ hc (u.pure_of_class_zero hJ hu).1
  exact ofPure_eval _ _

private theorem toPure_ofPure (hJ : trineProductForm.Tames J) (y : PureY D a l r i j z) :
    (ofPure (J := J) y).toPure hJ (ofPure_class_zero y) = y := by
  have hn : ((ofPure (J := J) y).toPure hJ (ofPure_class_zero y)).node = y.node := ofPure_eval _ _
  generalize (ofPure (J := J) y).toPure hJ (ofPure_class_zero y) = y' at hn ⊢
  obtain ⟨p, f, g, k⟩ := y'
  obtain ⟨q, f', g', k'⟩ := y
  change p = q at hn
  subst q
  rw [HalfTrajectory.eq_of_same_node (cupInputField_adapted (D l)) isPreconnected_Ici f f',
    HalfTrajectory.eq_of_same_node (cupInputField_adapted (D r)) isPreconnected_Ici g g',
    HalfTrajectory.eq_of_same_node (cupInputField_adapted (D a)) isPreconnected_Iic k k']

end Config

/-- The actual ordered binary carrier in the indicated expected degree. -/
@[expose] def ordinaryBinaryFamily (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (D : Fin 3 → ProjectiveDiffeomorph) (a l r : Fin 3) : MapFamily (Fin 4 × Fin 4) (Fin 4) Λ where
  moduli ij z := {u : Config J D a l r ij.1 ij.2 z //
    (z.val : ℤ) + trineRelativeMaslov u.relClass = ij.1.val + ij.2.val}
  relClass _ _ u := u.val.relClass

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
  {D : Fin 3 → ProjectiveDiffeomorph} {a l r : Fin 3} {i j z : Fin 4}

theorem ordinaryBinary_index (hJ : trineProductForm.Tames J)
    (u : (ordinaryBinaryFamily J D a l r).moduli (i, j) z) :
    0 ≤ trineRelativeMaslov ((ordinaryBinaryFamily J D a l r).relClass (i, j) z u) ∧
      (z.val : ℤ) + trineRelativeMaslov ((ordinaryBinaryFamily J D a l r).relClass (i, j) z u) =
        i.val + j.val :=
  ⟨u.val.maslov_nonneg hJ, u.property⟩

theorem ordinaryBinary_positive (hJ : trineProductForm.Tames J)
    (u : (ordinaryBinaryFamily J D a l r).moduli (i, j) z) :
    (ordinaryBinaryFamily J D a l r).relClass (i, j) z u = 0 ∨
      0 < trineRelativeMaslov ((ordinaryBinaryFamily J D a l r).relClass (i, j) z u) := by
  classical
  let v := u.val
  change v.relClass = 0 ∨ 0 < trineRelativeMaslov v.relClass
  by_cases h : v.nonconstantCount = 0
  · have hC : v.core.relClass = 0 := by
      by_contra hNe
      simp only [Config.nonconstantCount, hNe, ite_false] at h
      omega
    simp only [Config.nonconstantCount, hC, ite_true, zero_add] at h
    have hL : v.left.beadCount = 0 := by omega
    have hR : v.right.beadCount = 0 := by omega
    have hO : v.output.beadCount = 0 := by omega
    left
    rw [Config.relClass, hC, v.left.eq_bare hL, v.right.eq_bare hR, v.output.eq_bare hO]
    simp [InputArm.relClass, OutputArm.relClass]
  · have hP : 0 < v.nonconstantCount := Nat.pos_of_ne_zero h
    exact Or.inr (lt_of_lt_of_le (by positivity) (v.two_mul_nonconstantCount_le_maslov hJ))

/-- The zero-class fibre of this actual complete ordinary carrier is the
literal pure Morse Y in exactly the same model and cyclic order. -/
def ordinaryBinary_zeroClass_equiv_pure (hJ : trineProductForm.Tames J) (hdeg : i.val + j.val = z.val) :
    {u : (ordinaryBinaryFamily J D a l r).moduli (i, j) z //
      (ordinaryBinaryFamily J D a l r).relClass (i, j) z u = 0} ≃ PureY D a l r i j z where
  toFun u := u.val.val.toPure hJ u.property
  invFun y := ⟨⟨Config.ofPure y, by
    rw [Config.ofPure_class_zero, map_zero, add_zero]
    exact_mod_cast hdeg.symm⟩, Config.ofPure_class_zero y⟩
  left_inv u := Subtype.ext (Subtype.ext (Config.ofPure_toPure hJ _ u.property))
  right_inv y := Config.toPure_ofPure hJ y

/-- The classical square coefficient of the actual selected ordinary family.
The finite-fibre input supplies the finiteness needed for its whole count. -/
theorem ordinaryBinary_squareCoefficient (hJ : trineProductForm.Tames J)
    (t : ℝ) (h : IndependentFrames t) (hlr : l ≠ r)
    (hf : (ordinaryBinaryFamily J (frameModels t h) a l r).FiniteFibres) :
    ((ordinaryBinaryFamily J (frameModels t h) a l r).integralClassCount hf (1, 1) 2).coeff 0 = 1 := by
  rw [MapFamily.integralClassCount_coeff,
    Nat.card_congr (ordinaryBinary_zeroClass_equiv_pure hJ (by decide)),
    card_pureY_square t h hlr, Nat.cast_one]

/-- The classical cube coefficient of the same actual selected ordinary family. -/
theorem ordinaryBinary_cubeCoefficient (hJ : trineProductForm.Tames J)
    (t : ℝ) (h : IndependentFrames t) (hlr : l ≠ r)
    (hf : (ordinaryBinaryFamily J (frameModels t h) a l r).FiniteFibres) :
    ((ordinaryBinaryFamily J (frameModels t h) a l r).integralClassCount hf (1, 2) 3).coeff 0 = 1 := by
  rw [MapFamily.integralClassCount_coeff,
    Nat.card_congr (ordinaryBinary_zeroClass_equiv_pure hJ (by decide)),
    card_pureY_cube t h hlr, Nat.cast_one]

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
