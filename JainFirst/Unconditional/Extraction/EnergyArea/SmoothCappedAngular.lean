module

public import JainFirst.Floer.Cards.ClassInvariant2Chains
public import JainFirst.Floer.Cards.ClassInvariant2Sides
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Coned chains for an alternating partition of the disc boundary

The sides begin at the preceding end angle, with a forward circuit fixed by subtracting
(2\pi) before side zero. The end arcs occur only in the ambient chain.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Metric Set TauCeti
open scoped BigOperators Simplicial

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer
open HomologicalComplex.homotopyCofiber

set_option autoImplicit false
set_option maxHeartbeats 650000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "Cmap" f => SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ

variable {n : ℕ}

/-- The initial angle of a side is the preceding terminal end angle, lifted one turn
back for side zero. -/
def angularSideInitialAngle (endAngle : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then endAngle (Fin.last n) - 2 * Real.pi
  else endAngle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

@[simp] theorem angularSideInitialAngle_zero (endAngle : Fin (n + 1) → ℝ) :
    angularSideInitialAngle endAngle 0 = endAngle (Fin.last n) - 2 * Real.pi := rfl

@[simp] theorem angularSideInitialAngle_succ (endAngle : Fin (n + 1) → ℝ) (i : Fin n) :
    angularSideInitialAngle endAngle i.succ = endAngle i.castSucc := by
  simp [angularSideInitialAngle]
  rfl

variable (beginAngle endAngle : Fin (n + 1) → ℝ)

/-- The side arc, in the closed complex disc. -/
def angularSideArc (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (boundaryArc (angularSideInitialAngle endAngle i) (beginAngle i))

/-- The end arc, in the closed complex disc. -/
def angularEndArc (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (boundaryArc (beginAngle i) (endAngle i))

/-- The source two-chain obtained by coning each side and end arc to the origin. -/
def angularFundamentalChain : (Cₛ closedDisc).X 2 :=
  ∑ i, (simplexChain (boundarySector
    (boundaryArc (angularSideInitialAngle endAngle i) (beginAngle i))) +
    simplexChain (boundarySector (boundaryArc (beginAngle i) (endAngle i))))

/-- The source boundary chain with one edge for each oriented side and end. -/
def angularBoundaryChain : (Cₛ closedDisc).X 1 :=
  ∑ i, (simplexChain ((angularSideArc beginAngle endAngle i).comp orientedEdge) +
    simplexChain ((angularEndArc beginAngle endAngle i).comp orientedEdge))

private theorem exp_sub_two_pi (a : ℝ) :
    Complex.exp (((a - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) := by
  rw [show (((a - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
    (a : ℂ) * Complex.I - (2 * Real.pi : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- The source chain has exactly the side and end boundary edges. -/
theorem d_angularFundamentalChain :
    (Cₛ closedDisc).d 2 1 (angularFundamentalChain beginAngle endAngle) =
      angularBoundaryChain beginAngle endAngle := by
  let r (a : ℝ) : (Cₛ closedDisc).X 1 := simplexChain (radialEdge (boundaryArc a a 0))
  have hr₀ (a b : ℝ) : simplexChain (radialEdge (boundaryArc a b 0)) = r a := by
    congr 2
    exact Subtype.ext (by rw [boundaryArc_zero, boundaryArc_zero])
  have hr₁ (a b : ℝ) : simplexChain (radialEdge (boundaryArc a b 1)) = r b := by
    congr 2
    exact Subtype.ext (by rw [boundaryArc_one, boundaryArc_zero])
  have hp (a : ℝ) : r (a - 2 * Real.pi) = r a := by
    have h : boundaryArc (a - 2 * Real.pi) (a - 2 * Real.pi) 0 = boundaryArc a a 0 :=
      Subtype.ext (by simp only [boundaryArc_zero, exp_sub_two_pi])
    exact congrArg (fun z : discBoundary ↦ simplexChain (radialEdge z)) h
  simp only [angularFundamentalChain, map_sum, map_add, d_simplexChain_boundarySector,
    hr₀, hr₁]
  change (∑ i, (_ - r (beginAngle i) + r (angularSideInitialAngle endAngle i) +
    (_ - r (endAngle i) + r (beginAngle i)))) = angularBoundaryChain beginAngle endAngle
  rw [← sub_eq_zero]
  have hs : (∑ i, r (angularSideInitialAngle endAngle i)) = ∑ i, r (endAngle i) := by
    rw [Fin.sum_univ_succ (fun i ↦ r (angularSideInitialAngle endAngle i)),
      Fin.sum_univ_castSucc (fun i ↦ r (endAngle i))]
    simp only [angularSideInitialAngle_zero, angularSideInitialAngle_succ, hp]
    exact add_comm ..
  simp only [angularBoundaryChain, angularSideArc, angularEndArc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hs, ContinuousMap.comp_assoc]
  abel

variable {M ι : Type} [TopologicalSpace M]

/-- The literal coned relative class of a continuous disc with its given side lifts. -/
def angularConedClass (A : ι → Set M) (X : Fin (n + 1) → ι) (F : C(closedDisc, M))
    (side : ∀ i, C(ChordInterval, A (X i))) : ↥(PolygonClass (TopCat.of M) A) :=
  PolygonClass.ofChains (X := TopCat.of M) A
    ((Cmap F).f 2 (angularFundamentalChain beginAngle endAngle))
    (∑ i, PolygonClass.side (X := TopCat.of M) A (X i) 1 (simplexChain ((side i).comp orientedEdge)))

/-- The same coned class written with each coned simplex already pushed into the target. -/
theorem angularConedClass_eq_sum (A : ι → Set M) (X : Fin (n + 1) → ι)
    (F : C(closedDisc, M)) (side : ∀ i, C(ChordInterval, A (X i))) :
    angularConedClass beginAngle endAngle A X F side =
      PolygonClass.ofChains (X := TopCat.of M) A
        (∑ i, (simplexChain (F.comp (boundarySector
          (boundaryArc (angularSideInitialAngle endAngle i) (beginAngle i)))) +
          simplexChain (F.comp (boundarySector (boundaryArc (beginAngle i) (endAngle i))))))
        (∑ i, PolygonClass.side (X := TopCat.of M) A (X i) 1 (simplexChain ((side i).comp orientedEdge))) := by
  simp only [angularConedClass, angularFundamentalChain, map_sum, map_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1 <;> apply chainComplexMap_squareSimplexChain

/-- Adding an ambient three-boundary leaves the relative class unchanged. -/
theorem angularOfChains_eq_of_ambientBoundary (A : ι → Set M) (c c' : (Cₛ M).X 2)
    (l : (labelledChains (TopCat.of M) A).X 1) (w : (Cₛ M).X 3)
    (h : c - c' = (Cₛ M).d 3 2 w) :
    PolygonClass.ofChains (X := TopCat.of M) A c l = PolygonClass.ofChains (X := TopCat.of M) A c' l := by
  let f := labelledInclusion (TopCat.of M) A
  let Q := polygonComplex (TopCat.of M) A
  have hb : Q.pOpcycles 2 (inrX f 2 ((Cₛ M).d 3 2 w)) = 0 := by
    have hc : inrX f 2 ((Cₛ M).d 3 2 w) = Q.d 3 2 (inrX f 3 w) := by
      change _ = homotopyCofiber.d f 3 2 (inrX f 3 w)
      rw [← ModuleCat.comp_apply (inrX f 3), inrX_d]
      rfl
    rw [hc, ← ModuleCat.comp_apply, d_pOpcycles]
    rfl
  simp only [PolygonClass.ofChains]
  rw [← sub_eq_zero, ← map_sub]
  have hs :
      inrX f 2 c - inlX f 1 2 rfl l - (inrX f 2 c' - inlX f 1 2 rfl l) =
        inrX f 2 (c - c') := by rw [map_sub]; abel
  exact (congrArg (Q.pOpcycles 2) (hs.trans (congrArg (inrX f 2) h))).trans hb

/-- Two source two-chains with the same boundary yield the same ambient contribution
to a relative class after pushing them through the disc map. -/
theorem angularOfChains_eq_of_sourceBoundary (A : ι → Set M) (F : C(closedDisc, M))
    (c c' : (Cₛ closedDisc).X 2) (l : (labelledChains (TopCat.of M) A).X 1)
    (h : (Cₛ closedDisc).d 2 1 c = (Cₛ closedDisc).d 2 1 c') :
    PolygonClass.ofChains (X := TopCat.of M) A ((Cmap F).f 2 c) l =
      PolygonClass.ofChains (X := TopCat.of M) A ((Cmap F).f 2 c') l := by
  have hExact : (Cₛ closedDisc).ExactAt 2 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace Zₘ (TopCat.of closedDisc)
      (by decide : 2 ≠ 0)
  rw [(Cₛ closedDisc).exactAt_iff_range_eq_ker (i := 3) (j := 2) (k := 1)
    (ComplexShape.prev_eq' (ComplexShape.down ℕ)
      (show (ComplexShape.down ℕ).Rel 3 2 from rfl))
    (ComplexShape.next_eq' (ComplexShape.down ℕ)
      (show (ComplexShape.down ℕ).Rel 2 1 from rfl))] at hExact
  have hk : c - c' ∈ LinearMap.ker ((Cₛ closedDisc).d 2 1).hom := by
    change (Cₛ closedDisc).d 2 1 (c - c') = 0
    rw [map_sub, h, sub_self]
  rw [← hExact] at hk
  obtain ⟨w, hw⟩ := hk
  apply angularOfChains_eq_of_ambientBoundary A _ _ l ((Cmap F).f 3 w)
  rw [← map_sub, Hom.comm_apply]
  exact congrArg ((Cmap F).f 2) hw.symm

end JainFirst.Unconditional.Extraction.EnergyArea
