module

public import JainFirst.Pairwise.TrineNativeThomChainClass
public import JainFirst.FramedSquareThomWinding
public import JainFirst.Native.StripAnalysis.StripComplexFrameWinding
import all JainFirst.DiscBoundaryWinding
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.RelativeBoundaryCircleWinding
import all TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Actual determinant angles and the chord prisms

The winding of a relative square is the signed sum of the four actual
boundary angles.  A change of complex coordinates over the square changes
the horizontal angle by the difference of the two end-prism angles.  These
identities retain the actual paths, rather than choosing an integer with a
prescribed winding.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomologicalComplex TauCeti
open TauCeti.HurewiczOne
open scoped BigOperators unitInterval

namespace JainFirst.Pairwise.TrineThomChain

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "CircleCat" => TopCat.of Circle
set_option quotPrecheck false in
local notation "C₁" => (singularChains ℤ).obj CircleCat
local notation "Q" => squareBoundaryPair
set_option quotPrecheck false in
local notation "H₁" => (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ

/-- The swept angle of the specified continuous circle path. -/
def circlePathAngle (f : C(I, Circle)) : ℝ :=
  Circle.angleChange (⟨f, rfl, rfl⟩ : Path (f 0) (f 1))

theorem circlePathAngle_eq_of_lift (f : C(I, Circle))
    (θ : I → ℝ) (hθ : Continuous θ) (hf : ∀ t, Circle.exp (θ t) = f t) :
    circlePathAngle f = θ 1 - θ 0 :=
  Circle.angleChange_eq_sub _ hθ hf

theorem circlePathAngle_mul (f g : C(I, Circle)) :
    circlePathAngle (f * g) = circlePathAngle f + circlePathAngle g :=
  Circle.angleChange_mul (⟨f, rfl, rfl⟩ : Path (f 0) (f 1))
    (⟨g, rfl, rfl⟩ : Path (g 0) (g 1))

theorem circlePathAngle_inv (f : C(I, Circle)) :
    circlePathAngle f⁻¹ = -circlePathAngle f :=
  Circle.angleChange_inv (⟨f, rfl, rfl⟩ : Path (f 0) (f 1))

theorem circlePathAngle_const (c : Circle) :
    circlePathAngle (ContinuousMap.const I c) = 0 :=
  Circle.angleChange_refl c

/-- The endpoint-prism correction is the literal difference of the two
vertical angles of a continuous square of phases. -/
theorem circleSquare_prism_balance (F : C(I × I, Circle)) :
    circlePathAngle (F.comp ⟨fun t ↦ (1, t), continuous_const.prodMk continuous_id⟩) -
      circlePathAngle (F.comp ⟨fun t ↦ (0, t), continuous_const.prodMk continuous_id⟩) =
    circlePathAngle (F.comp ⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩) -
      circlePathAngle (F.comp ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩) := by
  let β : C(I, Circle) := F.comp ⟨fun s ↦ (0, s), continuous_const.prodMk continuous_id⟩
  have hβ : β 0 = Circle.exp (Complex.arg (β 0)) := (Circle.exp_arg _).symm
  let f := Circle.isCoveringMap_exp.liftPath β _ hβ
  have hF0 (s : I) : F (0, s) = Circle.exp (f s) :=
    (congr_fun (Circle.isCoveringMap_exp.liftPath_lifts β _ hβ) s).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy F f hF0
  have hΘ (t s : I) : Circle.exp (Θ (t, s)) = F (t, s) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f hF0) (t, s)
  rw [circlePathAngle_eq_of_lift _ (fun t ↦ Θ (1, t)) (by fun_prop) (fun t ↦ hΘ 1 t),
    circlePathAngle_eq_of_lift _ (fun t ↦ Θ (0, t)) (by fun_prop) (fun t ↦ hΘ 0 t),
    circlePathAngle_eq_of_lift _ (fun t ↦ Θ (t, 1)) (by fun_prop) (fun t ↦ hΘ t 1),
    circlePathAngle_eq_of_lift _ (fun t ↦ Θ (t, 0)) (by fun_prop) (fun t ↦ hΘ t 0)]
  ring

/-- Winding of the actual four-edge singular cycle, in the orientation
of the compactified strip square. -/
theorem circleHomologyWinding_fourPaths
    {x₀₀ x₁₀ x₀₁ x₁₁ : Circle}
    (bottom : Path x₀₀ x₁₀) (top : Path x₀₁ x₁₁)
    (left : Path x₀₀ x₀₁) (right : Path x₁₀ x₁₁)
    (z : (C₁).cycles 1)
    (hz : (C₁).iCycles 1 z =
      pathChain (X := CircleCat) ℤ bottom.toContinuousMap -
        pathChain (X := CircleCat) ℤ top.toContinuousMap +
      (pathChain (X := CircleCat) ℤ right.toContinuousMap -
        pathChain (X := CircleCat) ℤ left.toContinuousMap)) :
    (circleHomologyWinding (((C₁).homologyπ 1).hom z) : ℝ) * (2 * Real.pi) =
      Circle.angleChange bottom - Circle.angleChange top +
        (Circle.angleChange right - Circle.angleChange left) := by
  let p := bottom.trans right
  let q := top.symm.trans left.symm
  let γ := p.trans q
  let c : cycles₁ CircleCat :=
    ⟨pathChain (X := CircleCat) ℤ bottom.toContinuousMap -
      pathChain (X := CircleCat) ℤ top.toContinuousMap +
      (pathChain (X := CircleCat) ℤ right.toContinuousMap -
        pathChain (X := CircleCat) ℤ left.toContinuousMap),
      mem_cycles₁ (by
        simp only [map_add, map_sub, singularChains_d_pathChain, Path.coe_toContinuousMap,
          Path.source, Path.target]
        abel)⟩
  have hc : TauCeti.HurewiczOne.H₁.mk (X := CircleCat) c = loopClass (X := CircleCat) γ := by
    rw [loopClass_def, TauCeti.HurewiczOne.H₁.mk_eq_mk_iff]
    change c.val - pathChain (X := CircleCat) ℤ γ.toContinuousMap ∈ boundaries₁ CircleCat
    have h₀ := pathChain_add_sub_trans_mem_boundaries₁ (X := CircleCat) bottom right
    have h₁ := pathChain_add_sub_trans_mem_boundaries₁ (X := CircleCat) top.symm left.symm
    have h₂ := pathChain_add_sub_trans_mem_boundaries₁ (X := CircleCat) p q
    have htop := pathChain_add_symm_mem_boundaries₁ (X := CircleCat) top
    have hleft := pathChain_add_symm_mem_boundaries₁ (X := CircleCat) left
    convert sub_mem (sub_mem (add_mem (add_mem h₀ h₁) h₂) htop) hleft using 1
    dsimp only [c, p, q, γ]
    abel
  have he := H₁AddEquivHomology_mk c z hz
  rw [← he, hc]
  change (circleHomologyWinding (loopSingularHomologyClass γ) : ℝ) * (2 * Real.pi) = _
  rw [circleHomologyWinding_loopSingularHomologyClass, ← Circle.angleChange_eq_degree_mul]
  simp only [γ, p, q, Circle.angleChange_trans, Circle.angleChange_symm]
  ring

/-- The winding of an actual relative scalar square is computed from its
four normalized boundary paths, including both chord faces. -/
theorem complexRelativeWinding_square_angles (f : Q ⟶ complexPuncturedPair) :
    (complexRelativeWinding (TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass) : ℝ) *
        (2 * Real.pi) =
      circlePathAngle ((scalarSquareBoundaryPhase f).comp (squareBoundaryHorizontal 0 (Or.inl rfl))) -
        circlePathAngle ((scalarSquareBoundaryPhase f).comp (squareBoundaryHorizontal 1 (Or.inr rfl))) +
      (circlePathAngle ((scalarSquareBoundaryPhase f).comp (squareBoundaryVertical 1 (Or.inr rfl))) -
        circlePathAngle ((scalarSquareBoundaryPhase f).comp (squareBoundaryVertical 0 (Or.inl rfl)))) := by
  rw [complexRelativeWinding_square]
  let F := scalarSquareBoundaryPhase f
  let bottom := F.comp (squareBoundaryHorizontal 0 (Or.inl rfl))
  let top := F.comp (squareBoundaryHorizontal 1 (Or.inr rfl))
  let left := F.comp (squareBoundaryVertical 0 (Or.inl rfl))
  let right := F.comp (squareBoundaryVertical 1 (Or.inr rfl))
  let p₀ : Path (bottom 0) (bottom 1) := ⟨bottom, rfl, rfl⟩
  let p₁ : Path (left 1) (right 1) := ⟨top, rfl, rfl⟩
  let pl : Path (bottom 0) (left 1) := ⟨left, rfl, rfl⟩
  let pr : Path (bottom 1) (right 1) := ⟨right, rfl, rfl⟩
  change (circleHomologyWinding
    (homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom F)) Zₘ) 1
      ((Cₛ (Q).snd).homologyπ 1 orientedSquareBoundaryCycle)) : ℝ) * _ = _
  rw [moduleCat_homologyMap_homologyπ]
  have h := circleHomologyWinding_fourPaths p₀ p₁ pl pr
    (cyclesMap (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom F)) Zₘ) 1
      orientedSquareBoundaryCycle) ?_
  · exact h
  · change (Cₛ CircleCat).iCycles 1
      (cyclesMap (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom F)) Zₘ) 1
        orientedSquareBoundaryCycle) = _
    rw [moduleCat_iCycles_cyclesMap_apply, orientedSquareBoundaryCycle_chain]
    have he (p : C(I, Circle)) : squareSimplexChain (p.comp orientedEdge) =
        pathChain (X := CircleCat) ℤ p :=
      simplexChain_orientedEdge_eq_pathChain p
    simp only [squareFullBoundaryChain, map_add, map_sub, chainComplexMap_squareSimplexChain,
      TopCat.hom_ofHom, ← ContinuousMap.comp_assoc, he]
    rfl

variable {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)

local notation "T" => thomPair ℂ C.Fiber

/-- The horizontal angle read in an actual extending line frame. -/
def framedSquareHorizontalAngle (f : Q ⟶ T) (v : C(I × I, C.TotalSpace))
    (hv : ∀ q, (v q).2 ≠ 0)
    (hp : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj) : ℝ :=
  circlePathAngle ((scalarSquareBoundaryPhase (lineFrameCoefficientPairMap C f v hv hp)).comp
      (squareBoundaryHorizontal 0 (Or.inl rfl))) -
    circlePathAngle ((scalarSquareBoundaryPhase (lineFrameCoefficientPairMap C f v hv hp)).comp
      (squareBoundaryHorizontal 1 (Or.inr rfl)))

/-- The actual scalar phase along one whole chord face. -/
def framedSquareEndPhase (f : Q ⟶ T) (v : C(I × I, C.TotalSpace))
    (hv : ∀ q, (v q).2 ≠ 0)
    (hp : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj) (d : Bool) : C(I, Circle) :=
  (scalarSquareBoundaryPhase (lineFrameCoefficientPairMap C f v hv hp)).comp
    (squareBoundaryVertical (if d then 1 else 0) (by cases d <;> simp))

/-- All four actual coefficient phases compute the relative line winding. -/
theorem complexLineSectionWinding_framedSquare_angles
    (f : Q ⟶ T) (v : C(I × I, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hp : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj) :
    (complexLineSectionWinding f orientedSquareRelativeClass : ℝ) * (2 * Real.pi) =
      framedSquareHorizontalAngle C f v hv hp +
        (circlePathAngle (framedSquareEndPhase C f v hv hp true) -
          circlePathAngle (framedSquareEndPhase C f v hv hp false)) := by
  have h := complexLineSectionWinding_scaledSquare C
    (lineFrameCoefficientPairMap C f v hv hp) v hv
  rw [scaleFramePairMap_lineFrameCoefficientPairMap] at h
  rw [h]
  exact complexRelativeWinding_square_angles _

/-- Matching physical sections and extending frames give equal scalar
paths on paired chord faces, even when one is an input and the other an output. -/
theorem framedSquareEndPhase_eq (f g : Q ⟶ T)
    (v w : C(I × I, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hp : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj)
    (hq : ∀ q, (TopPair.Hom.fst g q).proj = (w q).proj) (d e : Bool)
    (hfg : ∀ t, TopPair.Hom.fst f (if d then 1 else 0, t) =
      TopPair.Hom.fst g (if e then 1 else 0, t))
    (hvw : ∀ t, v (if d then 1 else 0, t) = w (if e then 1 else 0, t)) :
    framedSquareEndPhase C f v hv hp d = framedSquareEndPhase C g w hw hq e := by
  apply ContinuousMap.ext
  intro t
  apply scalarSquareBoundaryPhase_eq_of_fst_eq
  rw [lineFrameCoefficientPairMap_fst_apply, lineFrameCoefficientPairMap_fst_apply]
  exact congrArg₂ (fun x y : C.TotalSpace ↦ @Div.div ℂ inferInstance x.2 y.2) (hfg t) (hvw t)

/-- The actual vertical coefficient paths cancel along a matched finite
chain. Consequently equality of the genuine line windings forces equality
of the horizontal determinant angles in the actual extending frames. -/
theorem framedSquareHorizontalAngle_eq_sum {N : ℕ}
    (f : Q ⟶ T) (g : Fin (N + 1) → (Q ⟶ T))
    (v : C(I × I, C.TotalSpace)) (w : Fin (N + 1) → C(I × I, C.TotalSpace))
    (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ i q, (w i q).2 ≠ 0)
    (hp : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj)
    (hq : ∀ i q, (TopPair.Hom.fst (g i) q).proj = (w i q).proj)
    (hwind : complexLineSectionWinding f orientedSquareRelativeClass =
      ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass)
    (hfl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst (g 0) (0, t))
    (hfr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst (g (Fin.last N)) (1, t))
    (hfm : ∀ i : Fin N, ∀ t, TopPair.Hom.fst (g i.castSucc) (1, t) =
      TopPair.Hom.fst (g i.succ) (0, t))
    (hvl : ∀ t, v (0, t) = w 0 (0, t))
    (hvr : ∀ t, v (1, t) = w (Fin.last N) (1, t))
    (hvm : ∀ i : Fin N, ∀ t, w i.castSucc (1, t) = w i.succ (0, t)) :
    framedSquareHorizontalAngle C f v hv hp =
      ∑ i, framedSquareHorizontalAngle C (g i) (w i) (hw i) (hq i) := by
  let l (i : Fin (N + 1)) := circlePathAngle (framedSquareEndPhase C (g i) (w i) (hw i) (hq i) false)
  let r (i : Fin (N + 1)) := circlePathAngle (framedSquareEndPhase C (g i) (w i) (hw i) (hq i) true)
  have hl := congrArg circlePathAngle
    (framedSquareEndPhase_eq C f (g 0) v (w 0) hv (hw 0) hp (hq 0) false false hfl hvl)
  have hr := congrArg circlePathAngle
    (framedSquareEndPhase_eq C f (g (Fin.last N)) v (w (Fin.last N)) hv (hw (Fin.last N))
      hp (hq (Fin.last N)) true true hfr hvr)
  have hm (i : Fin N) : r i.castSucc = l i.succ := congrArg circlePathAngle
    (framedSquareEndPhase_eq C (g i.castSucc) (g i.succ) (w i.castSucc) (w i.succ)
      (hw i.castSucc) (hw i.succ) (hq i.castSucc) (hq i.succ) true false (hfm i) (hvm i))
  have he : (∑ i, (r i - l i)) =
      circlePathAngle (framedSquareEndPhase C f v hv hp true) -
        circlePathAngle (framedSquareEndPhase C f v hv hp false) := by
    rw [sum_end_differences l r hm]
    exact congrArg₂ (· - ·) hr.symm hl.symm
  have hsum : (complexLineSectionWinding f orientedSquareRelativeClass : ℝ) * (2 * Real.pi) =
      (∑ i, framedSquareHorizontalAngle C (g i) (w i) (hw i) (hq i)) +
        (circlePathAngle (framedSquareEndPhase C f v hv hp true) -
          circlePathAngle (framedSquareEndPhase C f v hv hp false)) := by
    rw [hwind, Int.cast_sum, Finset.sum_mul]
    calc
      (∑ i, (complexLineSectionWinding (g i) orientedSquareRelativeClass : ℝ) * (2 * Real.pi)) =
          ∑ i, (framedSquareHorizontalAngle C (g i) (w i) (hw i) (hq i) + (r i - l i)) :=
        Finset.sum_congr rfl fun i _ ↦ complexLineSectionWinding_framedSquare_angles C (g i) (w i) (hw i) (hq i)
      _ = _ := by rw [Finset.sum_add_distrib, he]
  have hsource := complexLineSectionWinding_framedSquare_angles C f v hv hp
  exact add_right_cancel (hsource.symm.trans hsum)

end JainFirst.Pairwise.TrineThomChain
