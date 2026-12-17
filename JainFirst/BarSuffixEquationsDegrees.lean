module

public import JainFirst.BarSuffixEquationsCoordinates
public import JainFirst.HochschildBarGrading
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
import all JainFirst.BarSuffixEquationsCoordinates
import all JainFirst.ParityBarSuffix

/-!
# Degrees of suffix matrix coefficients

A coordinate in a homogeneous basis has the opposite degree to its basis vector.
Reading a coordinate in the suffix factor of a tensor product therefore gives the
required shifted degree of a twisting entry or an incoming row entry.
-/

public noncomputable section

open TauCeti
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

section Coordinates

variable {K : Type w} [Field K] {V : Type*} [AddCommMonoid V] [Module K V]
  {ι : Type*} [Fintype ι] (G : InternalGrading K V (ZMod 2))
  (b : Module.Basis ι K V) (s : ι → ZMod 2) (hb : ∀ i, b i ∈ G.piece (s i))

include hb

omit [Fintype ι] in
/-- A homogeneous vector has zero coordinates at basis vectors of a different parity. -/
theorem coord_eq_zero_of_degree_ne {p : ZMod 2} {x : V} (hx : x ∈ G.piece p)
    (j : ι) (hj : p ≠ s j) : b.repr x j = 0 := by
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  classical
  let P := JainFirst.HochschildBar.pieceProj G (s j)
  have he : b.coord j ∘ₗ P = b.coord j := by
    apply b.ext
    intro i
    change (b.coord j) (P (b i)) = (b.coord j) (b i)
    dsimp only [P]
    rw [JainFirst.HochschildBar.pieceProj_of_mem G (hb i)]
    by_cases h : s i = s j
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, map_zero]
      have hij : i ≠ j := fun h' ↦ h (congrArg s h')
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, hij]
  have hP : P x = 0 := by
    rw [JainFirst.HochschildBar.pieceProj_of_mem G hx, ite_eq_right hj]
  have h := LinearMap.congr_fun he x
  simpa only [LinearMap.comp_apply, hP, map_zero, Module.Basis.coord_apply] using h.symm

variable {M : Type*} [AddCommMonoid M] [Module K M] (H : InternalGrading K M (ZMod 2))

omit [Fintype ι] in
/-- Reading the suffix coordinate subtracts the degree of the corresponding basis vector. -/
theorem rightCoordinate_mem_piece {p : ZMod 2} {z : M ⊗[K] V}
    (hz : z ∈ (H.tensorProduct G).piece p) (j : ι) :
    rightCoordinate b j z ∈ H.piece (p - s j) := by
  apply InternalGrading.tensorProduct_piece_le_of_add_eq H G (C :=
    (H.piece (p - s j)).comap (rightCoordinate b j)) ?_ hz
  intro a c hac x hx y hy
  change rightCoordinate b j (x ⊗ₜ[K] y) ∈ H.piece (p - s j)
  rw [rightCoordinate_tmul]
  by_cases hc : c = s j
  · have ha : a = p - s j := by rw [← hac, hc]; abel
    rw [← ha]
    exact Submodule.smul_mem _ _ hx
  · rw [coord_eq_zero_of_degree_ne G b s hb hy j hc, zero_smul]
    exact Submodule.zero_mem _

end Coordinates

section Suffix

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)
  {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))
  (G : InternalGrading K (suffixes (Q := Q) X A Y N) (ZMod 2))
  (s : Fin l → ZMod 2) (hb : ∀ i, b i ∈ G.piece (-s i))

include hb

/-- The twisting degree follows from a homogeneous basis and the degrees of the two suffix maps.
The shifts are opposite to the suffix basis degrees. -/
theorem suffixTwisting_mem_piece (unit : Q.hom A A)
    (hunit : unit ∈ (Q.grading A A).piece 0)
    (hd : TauCeti.LinearMap.IsHomogeneous (suffixDifferential X A Y C N)
      G.piece G.piece (1 : ZMod 2))
    (hr : TauCeti.LinearMap.IsHomogeneous (stripSuffix X A Y N)
      G.piece ((Q.grading A A).tensorProduct G).piece (1 : ZMod 2)) (i j : Fin l) :
    suffixTwisting X A Y C b unit i j ∈ (Q.grading A A).piece (1 + s j - s i) := by
  rw [suffixTwisting_eq]
  apply Submodule.add_mem
  · by_cases hdeg : -s i + 1 = -s j
    · have he : (1 : ZMod 2) + s j - s i = 0 := by
        calc
          _ = (-s i + 1) + s j := by abel
          _ = 0 := by rw [hdeg, neg_add_cancel]
      rw [he]
      exact Submodule.smul_mem _ _ hunit
    · have hzero := coord_eq_zero_of_degree_ne (K := K) (V := suffixes (Q := Q) X A Y N)
        G b (fun i ↦ -s i) hb
        (hd.map_mem (hb i)) j hdeg
      rw [suffixScalar, hzero, zero_smul]
      exact Submodule.zero_mem _
  · have h := rightCoordinate_mem_piece (K := K) (V := suffixes (Q := Q) X A Y N)
      G b (fun i ↦ -s i) hb (Q.grading A A)
      (hr.map_mem (hb i)) j
    convert h using 1 <;> congr 1; abel

omit C [CharP K 2] in
/-- A degree-zero first cut gives the required shifted parity of the incoming row. -/
theorem suffixInput_mem_piece (z : Chains (Q := Q) X A Y)
    (hz : firstCut X A Y N z ∈ ((Q.grading X A).tensorProduct G).piece 0) (j : Fin l) :
    suffixInput X A Y b z j ∈ (Q.grading X A).piece (s j) := by
  have h := rightCoordinate_mem_piece (K := K) (V := suffixes (Q := Q) X A Y N)
    G b (fun i ↦ -s i) hb (Q.grading X A) hz j
  simpa only [zero_sub, neg_neg, suffixInput, rightCoordinate, LinearMap.comp_apply,
    LinearEquiv.coe_coe] using h

omit C [CharP K 2] in
/-- A parity-preserving output gives the required shifted parity of the outgoing column. -/
theorem suffixOutput_mem_piece
    (hout : TauCeti.LinearMap.IsHomogeneous (suffixOutput X A Y N)
      G.piece (Q.grading A Y).piece (0 : ZMod 2)) (i : Fin l) :
    suffixOutput X A Y N (b i) ∈ (Q.grading A Y).piece (-s i) := by
  simpa only [add_zero] using hout.map_mem (hb i)

end Suffix

end JainFirst.AInfinityCategory.TwoSidedBar
