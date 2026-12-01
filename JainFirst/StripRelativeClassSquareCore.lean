module

public import JainFirst.RelativeEvaluationCore
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Topology.Homotopy.TopCat.ToSSet
public import Mathlib.Topology.UnitInterval
import all JainFirst.RelativeEvaluationCore
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# The labelled class of a square with constant vertical sides

A continuous map of the unit square whose bottom edge lies on the first label, whose top edge
lies on the second label and whose two vertical edges are constant represents a class in
`PolygonClass`. The square is cut along its diagonal into two singular triangles, taken with
opposite signs, and its bottom and top edges are the labelled sides.

The class does not change under a homotopy through such squares that keeps the two vertical
edges at the same points. The proof compares the chain homotopies of the singular chains of the
square, of its two horizontal edges and of a point. The chain homotopy of a point vanishes on
one-chains and sends zero-chains to boundaries, which disposes of the constant ends.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity MonoidalCategory Opposite
open HomologicalComplex HomologicalComplex.homotopyCofiber TauCeti
open scoped Simplicial unitInterval

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" g:max => SSet.chainComplexMap (TopCat.toSSet.map g) Zₘ

section Chains

/-- The integral singular chain carried by a single continuous simplex. -/
def squareSimplexChain {X : TopCat.{0}} {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    (Cₛ X).X n :=
  ((TopCat.toSSet.obj X).ιChainComplex (R := Zₘ) ((X.toSSetObjEquiv (op ⦋n⦌)).symm f)).hom 1

/-- The chain of a simplex is the generator of that simplex with coefficient one. -/
theorem squareSimplexChain_eq {X : TopCat.{0}} {n : ℕ}
    (f : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    squareSimplexChain f =
      ((TopCat.toSSet.obj X).ιChainComplex (R := Zₘ)
        ((X.toSSetObjEquiv (op ⦋n⦌)).symm f)).hom 1 := by
  rw [squareSimplexChain]

/-- A continuous map acts on the chain of a simplex by composition. -/
theorem chainComplexMap_squareSimplexChain {X Y : TopCat.{0}} (g : X ⟶ Y) {n : ℕ}
    (f : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    (SSet.chainComplexMap (TopCat.toSSet.map g) Zₘ).f n (squareSimplexChain f) =
      squareSimplexChain (g.hom.comp f) := by
  rw [squareSimplexChain, ← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]
  rfl

/-- The face of a standard simplex opposite a vertex. -/
abbrev simplexFace {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map i.succAbove, by fun_prop⟩

/-- The boundary of the chain of a simplex is the alternating sum of the chains of its faces. -/
theorem d_squareSimplexChain {X : TopCat.{0}} {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 2)), X)) :
    (Cₛ X).d (n + 1) n (squareSimplexChain f) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        squareSimplexChain (f.comp (simplexFace i)) := by
  rw [squareSimplexChain, ← ModuleCat.comp_apply, SSet.ιChainComplex_d]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply]
  rfl

/-- The boundary of a singular triangle. -/
theorem d_squareSimplexChain_two {X : TopCat.{0}} (f : C(StdSimplex ℝ (Fin 3), X)) :
    (Cₛ X).d 2 1 (squareSimplexChain f) =
      squareSimplexChain (f.comp (simplexFace 0)) - squareSimplexChain (f.comp (simplexFace 1)) +
        squareSimplexChain (f.comp (simplexFace 2)) := by
  refine (d_squareSimplexChain (n := 1) f).trans ((Fin.sum_univ_three _).trans ?_)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, even_two,
    Even.neg_pow, one_pow]
  abel

/-- The boundary of a singular edge. -/
theorem d_squareSimplexChain_one {X : TopCat.{0}} (f : C(StdSimplex ℝ (Fin 2), X)) :
    (Cₛ X).d 1 0 (squareSimplexChain f) =
      squareSimplexChain (f.comp (simplexFace 0)) -
        squareSimplexChain (f.comp (simplexFace 1)) := by
  refine (d_squareSimplexChain (n := 0) f).trans ((Fin.sum_univ_two _).trans ?_)
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul]
  abel

/-- Two homotopic chain maps differ by the boundary of the homotopy and the homotopy of the
boundary, in positive degrees. -/
theorem homotopy_apply_succ {C D : ChainComplex (ModuleCat ℤ) ℕ} {f g : C ⟶ D}
    (h : Homotopy f g) (n : ℕ) (x : C.X (n + 1)) :
    f.f (n + 1) x = h.hom n (n + 1) (C.d (n + 1) n x) +
      D.d (n + 2) (n + 1) (h.hom (n + 1) (n + 2) x) + g.f (n + 1) x := by
  have hc := ConcreteCategory.congr_hom (h.comm (n + 1)) x
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) from rfl)] at hc
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply] using hc

/-- In degree zero, two homotopic chain maps differ by the boundary of the homotopy. -/
theorem homotopy_apply_zero {C D : ChainComplex (ModuleCat ℤ) ℕ} {f g : C ⟶ D}
    (h : Homotopy f g) (x : C.X 0) :
    f.f 0 x = D.d 1 0 (h.hom 0 1 x) + g.f 0 x := by
  have hc := ConcreteCategory.congr_hom (h.comm 0) x
  rw [Homotopy.dNext_zero_chainComplex,
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at hc
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply, zero_add] using hc

/-- Chain homotopies induced by topological homotopies are natural in squares of maps. -/
theorem toSSet_chainHomotopy_comm {X Y X' Y' : TopCat.{0}} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (H : TopCat.Homotopy f g) (H' : TopCat.Homotopy f' g') (u : X ⟶ X') (v : Y ⟶ Y')
    (huv : ∀ x τ, H' (τ, u x) = v (H (τ, x))) (n m : ℕ) (z : (Cₛ X).X n) :
    (H'.toSSet.chainComplexMap Zₘ).hom n m
        ((SSet.chainComplexMap (TopCat.toSSet.map u) Zₘ).f n z) =
      (SSet.chainComplexMap (TopCat.toSSet.map v) Zₘ).f m
        ((H.toSSet.chainComplexMap Zₘ).hom n m z) := by
  have htop : u ▷ TopCat.I ≫ H'.h = H.h ≫ v := by
    ext p
    exact huv p.1 (TopCat.I.homeomorph p.2)
  have hu : TopCat.toSSet.map u ▷ Δ[1] ≫ H'.toSSet.h = H.toSSet.h ≫ TopCat.toSSet.map v := by
    simp [TopCat.Homotopy.toSSet, ← whisker_exchange_assoc, ← Functor.map_comp, htop]
  have := SSet.Homotopy.chainComplexMap_hom_comm H.toSSet H'.toSSet hu Zₘ n m
  exact ConcreteCategory.congr_hom this z

end Chains

section Point

/-- The one-point space. -/
abbrev pointSpace : TopCat.{0} := TopCat.of PUnit

private theorem point_simplex_eq {n : SimplexCategoryᵒᵖ}
    (a b : (TopCat.toSSet.obj pointSpace).obj n) :
    a = b :=
  (pointSpace.toSSetObjEquiv n).injective (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- The boundary of one-chains of a point vanishes. -/
theorem point_d_one_zero : (Cₛ pointSpace).d 1 0 = 0 := by
  refine SSet.chainComplex_hom_ext fun x ↦ ?_
  rw [SSet.ιChainComplex_d (n := 0), Fin.sum_univ_two,
    point_simplex_eq ((TopCat.toSSet.obj pointSpace).δ 1 x)
      ((TopCat.toSSet.obj pointSpace).δ 0 x)]
  simp

private def pointSection :
    (Cₛ pointSpace).X 1 ⟶ (Cₛ pointSpace).X 2 :=
  Cofan.IsColimit.desc (SSet.isColimitChainComplexXCofan _ Zₘ 1)
    fun _ ↦ (TopCat.toSSet.obj pointSpace).ιChainComplex (R := Zₘ)
      ((pointSpace.toSSetObjEquiv (op ⦋2⦌)).symm (ContinuousMap.const _ PUnit.unit))

@[reassoc]
private theorem ι_pointSection (x : (TopCat.toSSet.obj pointSpace) _⦋1⦌)
    (y : (TopCat.toSSet.obj pointSpace) _⦋2⦌) :
    (TopCat.toSSet.obj pointSpace).ιChainComplex (R := Zₘ) x ≫ pointSection =
      (TopCat.toSSet.obj pointSpace).ιChainComplex y := by
  rw [point_simplex_eq y]
  exact Cofan.IsColimit.fac (SSet.isColimitChainComplexXCofan _ Zₘ 1) _ x

@[reassoc]
private theorem ι_d_two_one (y : (TopCat.toSSet.obj pointSpace) _⦋2⦌)
    (x : (TopCat.toSSet.obj pointSpace) _⦋1⦌) :
    (TopCat.toSSet.obj pointSpace).ιChainComplex (R := Zₘ) y ≫ (Cₛ pointSpace).d 2 1 =
      (TopCat.toSSet.obj pointSpace).ιChainComplex x := by
  rw [SSet.ιChainComplex_d (n := 1), Fin.sum_univ_three,
    point_simplex_eq ((TopCat.toSSet.obj pointSpace).δ 0 y) x,
    point_simplex_eq ((TopCat.toSSet.obj pointSpace).δ 1 y) x,
    point_simplex_eq ((TopCat.toSSet.obj pointSpace).δ 2 y) x]
  simp

/-- The boundary from two-chains to one-chains of a point is bijective. -/
theorem point_d_two_one_bijective : Function.Bijective ((Cₛ pointSpace).d 2 1) := by
  have h₁ : (Cₛ pointSpace).d 2 1 ≫ pointSection = 𝟙 _ := by
    refine SSet.chainComplex_hom_ext fun y ↦ ?_
    let x : (TopCat.toSSet.obj pointSpace) _⦋1⦌ :=
      (pointSpace.toSSetObjEquiv (op ⦋1⦌)).symm (ContinuousMap.const _ PUnit.unit)
    rw [ι_d_two_one_assoc y x, ι_pointSection x y, Category.comp_id]
  have h₂ : pointSection ≫ (Cₛ pointSpace).d 2 1 = 𝟙 _ := by
    refine SSet.chainComplex_hom_ext fun x ↦ ?_
    let y : (TopCat.toSSet.obj pointSpace) _⦋2⦌ :=
      (pointSpace.toSSetObjEquiv (op ⦋2⦌)).symm (ContinuousMap.const _ PUnit.unit)
    rw [ι_pointSection_assoc x y, ι_d_two_one y x, Category.comp_id]
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨pointSection b, ?_⟩⟩
  · have ha := ConcreteCategory.congr_hom h₁ a
    have hb := ConcreteCategory.congr_hom h₁ b
    simp only [ModuleCat.comp_apply, ModuleCat.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  · simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using ConcreteCategory.congr_hom h₂ b

/-- A chain homotopy between equal chain maps on a point vanishes on one-chains. -/
theorem point_homotopy_one_eq_zero {f : (Cₛ pointSpace) ⟶ (Cₛ pointSpace)} (h : Homotopy f f)
    (x : (Cₛ pointSpace).X 1) : h.hom 1 2 x = 0 := by
  have hx : f.f 1 x = h.hom 0 1 ((Cₛ pointSpace).d 1 0 x) +
      (Cₛ pointSpace).d 2 1 (h.hom 1 2 x) + f.f 1 x := homotopy_apply_succ h 0 x
  rw [point_d_one_zero] at hx
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, zero_add] at hx
  have h0 : (Cₛ pointSpace).d 2 1 (h.hom 1 2 x) = 0 := by
    have := congrArg (· - f.f 1 x) hx
    simpa using this.symm
  exact point_d_two_one_bijective.1 (h0.trans (map_zero _).symm)

end Point

section Square

/-- The weight of a vertex, as a point of the unit interval. -/
def simplexWeight {n : ℕ} (i : Fin (n + 1)) : C(StdSimplex ℝ (Fin (n + 1)), I) :=
  ⟨fun x ↦ ⟨x.weights i, x.weights_nonneg i, x.weights_apply_le_one i⟩,
    (StdSimplex.continuous_weights_apply ℝ i).subtype_mk _⟩

private def symmMap : C(I, I) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- The affine triangle with vertices `(0, 0)`, `(1, 0)` and `(1, 1)`. -/
def squareLowerTriangle : C(StdSimplex ℝ (Fin 3), I × I) :=
  (symmMap.comp (simplexWeight 0)).prodMk (simplexWeight 2)

/-- The affine triangle with vertices `(0, 0)`, `(0, 1)` and `(1, 1)`. -/
def squareUpperTriangle : C(StdSimplex ℝ (Fin 3), I × I) :=
  (simplexWeight 2).prodMk (symmMap.comp (simplexWeight 0))

/-- The horizontal edge at height `t`, from left to right. -/
def squareHorizontalEdge (t : I) : C(StdSimplex ℝ (Fin 2), I × I) :=
  (simplexWeight 1).prodMk (ContinuousMap.const _ t)

/-- The vertical edge at abscissa `s`, from bottom to top. -/
def squareVerticalEdge (s : I) : C(StdSimplex ℝ (Fin 2), I × I) :=
  (ContinuousMap.const _ s).prodMk (simplexWeight 1)

/-- The diagonal edge from `(0, 0)` to `(1, 1)`. -/
def squareDiagonalEdge : C(StdSimplex ℝ (Fin 2), I × I) :=
  (simplexWeight 1).prodMk (simplexWeight 1)

theorem coe_simplexWeight {n : ℕ} (i : Fin (n + 1)) (x : StdSimplex ℝ (Fin (n + 1))) :
    (simplexWeight i x : ℝ) = x.weights i := by
  rfl

theorem coe_squareLowerTriangle (x : StdSimplex ℝ (Fin 3)) :
    ((squareLowerTriangle x).1 : ℝ) = 1 - x.weights 0 ∧
      ((squareLowerTriangle x).2 : ℝ) = x.weights 2 := by
  exact ⟨rfl, rfl⟩

theorem coe_squareUpperTriangle (x : StdSimplex ℝ (Fin 3)) :
    ((squareUpperTriangle x).1 : ℝ) = x.weights 2 ∧
      ((squareUpperTriangle x).2 : ℝ) = 1 - x.weights 0 := by
  exact ⟨rfl, rfl⟩

private theorem one_sub_weights_zero (x : StdSimplex ℝ (Fin 2)) :
    1 - x.weights 0 = x.weights 1 := by
  linarith [x.total_fin_two]

private theorem face_weight {i : Fin 3} {k : Fin 3} {j : Fin 2} (h : i.succAbove j = k)
    (x : StdSimplex ℝ (Fin 2)) : (simplexFace i x).weights k = x.weights j :=
  StdSimplex.weights_map_succAbove_of_eq h x

private theorem face_weight_self (i : Fin 3) (x : StdSimplex ℝ (Fin 2)) :
    (simplexFace i x).weights i = 0 :=
  StdSimplex.weights_map_succAbove_self i x

private theorem symm_coe (x : I) : ((symmMap x : I) : ℝ) = 1 - x := rfl

theorem squareLowerTriangle_face_zero :
    squareLowerTriangle.comp (simplexFace 0) = squareVerticalEdge 1 := by
  ext x
  · change 1 - (simplexFace 0 x).weights 0 = (1 : ℝ)
    rw [face_weight_self, sub_zero]
  · exact face_weight (show (0 : Fin 3).succAbove 1 = 2 from rfl) x

theorem squareLowerTriangle_face_one :
    squareLowerTriangle.comp (simplexFace 1) = squareDiagonalEdge := by
  ext x
  · change 1 - (simplexFace 1 x).weights 0 = x.weights 1
    rw [face_weight (show (1 : Fin 3).succAbove 0 = 0 from rfl), one_sub_weights_zero]
  · exact face_weight (show (1 : Fin 3).succAbove 1 = 2 from rfl) x

theorem squareLowerTriangle_face_two :
    squareLowerTriangle.comp (simplexFace 2) = squareHorizontalEdge 0 := by
  ext x
  · change 1 - (simplexFace 2 x).weights 0 = x.weights 1
    rw [face_weight (show (2 : Fin 3).succAbove 0 = 0 from rfl), one_sub_weights_zero]
  · exact face_weight_self 2 x

theorem squareUpperTriangle_face_zero :
    squareUpperTriangle.comp (simplexFace 0) = squareHorizontalEdge 1 := by
  ext x
  · exact face_weight (show (0 : Fin 3).succAbove 1 = 2 from rfl) x
  · change 1 - (simplexFace 0 x).weights 0 = (1 : ℝ)
    rw [face_weight_self, sub_zero]

theorem squareUpperTriangle_face_one :
    squareUpperTriangle.comp (simplexFace 1) = squareDiagonalEdge := by
  ext x
  · exact face_weight (show (1 : Fin 3).succAbove 1 = 2 from rfl) x
  · change 1 - (simplexFace 1 x).weights 0 = x.weights 1
    rw [face_weight (show (1 : Fin 3).succAbove 0 = 0 from rfl), one_sub_weights_zero]

theorem squareUpperTriangle_face_two :
    squareUpperTriangle.comp (simplexFace 2) = squareVerticalEdge 0 := by
  ext x
  · exact face_weight_self 2 x
  · change 1 - (simplexFace 2 x).weights 0 = x.weights 1
    rw [face_weight (show (2 : Fin 3).succAbove 0 = 0 from rfl), one_sub_weights_zero]

/-- The boundary of the diagonally cut square is its oriented boundary loop. -/
theorem d_squareTriangles :
    (Cₛ (TopCat.of (I × I))).d 2 1
        (squareSimplexChain (X := TopCat.of (I × I)) squareLowerTriangle -
          squareSimplexChain (X := TopCat.of (I × I)) squareUpperTriangle) =
      squareSimplexChain (X := TopCat.of (I × I)) (squareHorizontalEdge 0) -
        squareSimplexChain (X := TopCat.of (I × I)) (squareHorizontalEdge 1) +
        (squareSimplexChain (X := TopCat.of (I × I)) (squareVerticalEdge 1) -
          squareSimplexChain (X := TopCat.of (I × I)) (squareVerticalEdge 0)) := by
  rw [map_sub, d_squareSimplexChain_two, d_squareSimplexChain_two,
    squareLowerTriangle_face_zero, squareLowerTriangle_face_one, squareLowerTriangle_face_two,
    squareUpperTriangle_face_zero, squareUpperTriangle_face_one, squareUpperTriangle_face_two]
  abel

/-- The horizontal edge of the square at height `t`. -/
def squareEdgeSet (t : I) : Set (I × I) := {p | p.2 = t}

/-- The horizontal edge at height `t`, as a path in that edge. -/
def squareEdgePath (t : I) : C(StdSimplex ℝ (Fin 2), squareEdgeSet t) :=
  ⟨fun x ↦ ⟨squareHorizontalEdge t x, rfl⟩,
    (squareHorizontalEdge t).continuous.subtype_mk _⟩

private theorem weights_fin_one (x : StdSimplex ℝ (Fin 1)) : x.weights 0 = 1 := by
  simp

/-- The corner of a horizontal edge at abscissa `s`. -/
def squareEdgeCorner (t s : I) : squareEdgeSet t := ⟨(s, t), rfl⟩

/-- The boundary of a horizontal edge is its right endpoint minus its left endpoint. -/
theorem d_squareEdgePath (t : I) :
    (Cₛ (TopCat.of (squareEdgeSet t))).d 1 0
        (squareSimplexChain (X := TopCat.of (squareEdgeSet t)) (squareEdgePath t)) =
      squareSimplexChain (X := TopCat.of (squareEdgeSet t))
          (ContinuousMap.const _ (squareEdgeCorner t 1)) -
        squareSimplexChain (X := TopCat.of (squareEdgeSet t))
          (ContinuousMap.const _ (squareEdgeCorner t 0)) := by
  rw [d_squareSimplexChain_one]
  have h₀ : (squareEdgePath t).comp (simplexFace 0) =
      ContinuousMap.const _ (squareEdgeCorner t 1) := by
    refine ContinuousMap.ext fun x ↦ Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    exact (StdSimplex.weights_map_succAbove_of_eq (show (0 : Fin 2).succAbove 0 = 1 from rfl)
      x).trans (weights_fin_one x)
  have h₁ : (squareEdgePath t).comp (simplexFace 1) =
      ContinuousMap.const _ (squareEdgeCorner t 0) := by
    refine ContinuousMap.ext fun x ↦ Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    exact StdSimplex.weights_map_succAbove_self (1 : Fin 2) x
  rw [h₀, h₁]

end Square

section Cone

private lemma cone_d_sub_succ {A B : ChainComplex (ModuleCat ℤ) ℕ} (φ : A ⟶ B) (n : ℕ)
    (c : B.X (n + 2)) (l : A.X (n + 1)) :
    (homotopyCofiber φ).d (n + 2) (n + 1) (inrX φ (n + 2) c - inlX φ (n + 1) (n + 2) rfl l) =
      inrX φ (n + 1) (B.d (n + 2) (n + 1) c - φ.f (n + 1) l) +
        inlX φ n (n + 1) rfl (A.d (n + 1) n l) := by
  change d φ (n + 2) (n + 1) (inrX φ (n + 2) c - inlX φ (n + 1) (n + 2) rfl l) = _
  rw [map_sub, ← ModuleCat.comp_apply (inrX φ (n + 2)),
    ← ModuleCat.comp_apply (inlX φ (n + 1) (n + 2) rfl), inrX_d,
    inlX_d φ (n + 2) (n + 1) n rfl rfl]
  change inrX φ (n + 1) (B.d (n + 2) (n + 1) c) -
    (-inlX φ n (n + 1) rfl (A.d (n + 1) n l) + inrX φ (n + 1) (φ.f (n + 1) l)) = _
  rw [map_sub]
  abel

end Cone

section LabelledSquare

variable {M : Type} [TopologicalSpace M] {L : Fin 2 → Set M} {xm xp : M}

variable (L xm xp) in
/-- A continuous square whose bottom edge lies on `L 0`, whose top edge lies on `L 1`, and whose
left and right edges are constant at `xm` and `xp`. -/
structure LabelledSquare where
  /-- The underlying map of the square. -/
  toContinuousMap : C(I × I, M)
  /-- The bottom edge lies on the first label. -/
  mem_bottom : ∀ s, toContinuousMap (s, 0) ∈ L 0
  /-- The top edge lies on the second label. -/
  mem_top : ∀ s, toContinuousMap (s, 1) ∈ L 1
  /-- The left edge is constant. -/
  apply_left : ∀ t, toContinuousMap (0, t) = xm
  /-- The right edge is constant. -/
  apply_right : ∀ t, toContinuousMap (1, t) = xp

namespace LabelledSquare

/-- The square as a morphism of topological spaces. -/
def hom (w : LabelledSquare L xm xp) : TopCat.of (I × I) ⟶ TopCat.of M :=
  TopCat.ofHom w.toContinuousMap

/-- A map of the square restricted to a horizontal edge with values in a label. -/
def edgeHom (g : C(I × I, M)) (j : Fin 2) (t : I) (hg : ∀ s, g (s, t) ∈ L j) :
    TopCat.of (squareEdgeSet t) ⟶ TopCat.of (L j) :=
  TopCat.ofHom ⟨fun p ↦ ⟨g p.1, (Prod.ext rfl p.2 : p.1 = (p.1.1, t)) ▸ hg p.1.1⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The bottom edge, as a path in the first label. -/
def bottomPath (w : LabelledSquare L xm xp) : C(StdSimplex ℝ (Fin 2), L 0) :=
  (edgeHom w.toContinuousMap 0 0 w.mem_bottom).hom.comp (squareEdgePath 0)

/-- The top edge, as a path in the second label. -/
def topPath (w : LabelledSquare L xm xp) : C(StdSimplex ℝ (Fin 2), L 1) :=
  (edgeHom w.toContinuousMap 1 1 w.mem_top).hom.comp (squareEdgePath 1)

theorem coe_bottomPath (w : LabelledSquare L xm xp) (x : StdSimplex ℝ (Fin 2)) :
    (w.bottomPath x : M) = w.toContinuousMap (simplexWeight 1 x, 0) := by
  rfl

theorem coe_topPath (w : LabelledSquare L xm xp) (x : StdSimplex ℝ (Fin 2)) :
    (w.topPath x : M) = w.toContinuousMap (simplexWeight 1 x, 1) := by
  rfl

/-- The labelled class of a square. Its ambient chain is the lower triangle minus the upper
triangle, and its labelled sides are the bottom edge on `L 0` minus the top edge on `L 1`. -/
def polygonClass (w : LabelledSquare L xm xp) : PolygonClass (TopCat.of M) L :=
  PolygonClass.ofChains (X := TopCat.of M) L
    (squareSimplexChain (X := TopCat.of M) (w.toContinuousMap.comp squareLowerTriangle) -
      squareSimplexChain (X := TopCat.of M) (w.toContinuousMap.comp squareUpperTriangle))
    (PolygonClass.side (X := TopCat.of M) L 0 1 (squareSimplexChain w.bottomPath) -
      PolygonClass.side (X := TopCat.of M) L 1 1 (squareSimplexChain w.topPath))

/-- Unfolding the labelled class of a square. -/
theorem polygonClass_eq (w : LabelledSquare L xm xp) :
    w.polygonClass = PolygonClass.ofChains (X := TopCat.of M) L
      (squareSimplexChain (X := TopCat.of M) (w.toContinuousMap.comp squareLowerTriangle) -
        squareSimplexChain (X := TopCat.of M) (w.toContinuousMap.comp squareUpperTriangle))
      (PolygonClass.side (X := TopCat.of M) L 0 1 (squareSimplexChain w.bottomPath) -
        PolygonClass.side (X := TopCat.of M) L 1 1 (squareSimplexChain w.topPath)) := by
  rw [polygonClass]

/-- The homotopy of edge maps induced by a homotopy of squares keeping an edge on a label. -/
def edgeHomotopy {g₀ g₁ : C(I × I, M)} (H : g₀.Homotopy g₁) (j : Fin 2) (t : I)
    (h₀ : ∀ s, g₀ (s, t) ∈ L j) (h₁ : ∀ s, g₁ (s, t) ∈ L j)
    (hH : ∀ τ s, H (τ, (s, t)) ∈ L j) :
    TopCat.Homotopy (edgeHom g₀ j t h₀) (edgeHom g₁ j t h₁) where
  toFun q := ⟨H (q.1, q.2.1), (Prod.ext rfl q.2.2 : q.2.1 = (q.2.1.1, t)) ▸ hH q.1 q.2.1.1⟩
  continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left p := Subtype.ext (H.apply_zero p.1)
  map_one_left p := Subtype.ext (H.apply_one p.1)

end LabelledSquare

private theorem chainComplexMap_id_apply {X : TopCat.{0}} (n : ℕ) (x : (Cₛ X).X n) :
    (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) Zₘ).f n x = x := by
  simp

private theorem chainComplexMap_comp_apply {X Y Z : TopCat.{0}} (a : X ⟶ Y) (b : Y ⟶ Z)
    (n : ℕ) (x : (Cₛ X).X n) :
    (SSet.chainComplexMap (TopCat.toSSet.map b) Zₘ).f n
        ((SSet.chainComplexMap (TopCat.toSSet.map a) Zₘ).f n x) =
      (SSet.chainComplexMap (TopCat.toSSet.map (a ≫ b)) Zₘ).f n x := by
  have h : (SSet.chainComplexMap (TopCat.toSSet.map a) Zₘ).f n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map b) Zₘ).f n =
      (SSet.chainComplexMap (TopCat.toSSet.map (a ≫ b)) Zₘ).f n := by
    refine SSet.chainComplex_hom_ext fun y ↦ ?_
    rw [SSet.ι_chainComplexMap_f_assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
      Functor.map_comp]
    rfl
  exact ConcreteCategory.congr_hom h x

/-- The constant homotopy of the identity of a point. -/
abbrev pointRefl : TopCat.Homotopy (𝟙 pointSpace) (𝟙 pointSpace) :=
  TopCat.Homotopy.refl _

/-- The chain homotopy of a homotopy that is stationary on a vertical edge vanishes on it. -/
private theorem vertical_homotopy_eq_zero {Y : TopCat.{0}} {F₀ F₁ : TopCat.of (I × I) ⟶ Y}
    (H : TopCat.Homotopy F₀ F₁) (s : I) (y : Y) (hy : ∀ τ t, H (τ, (s, t)) = y) :
    (H.toSSet.chainComplexMap Zₘ).hom 1 2
      (squareSimplexChain (X := TopCat.of (I × I)) (squareVerticalEdge s)) = 0 := by
  let e : TopCat.of I ⟶ TopCat.of (I × I) :=
    TopCat.ofHom ((ContinuousMap.const _ s).prodMk (ContinuousMap.id _))
  let toPt : TopCat.of I ⟶ pointSpace := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  let cy : pointSpace ⟶ Y := TopCat.ofHom (ContinuousMap.const _ y)
  let HI := TopCat.Homotopy.refl toPt
  let z := squareSimplexChain (X := TopCat.of I) (n := 1) (simplexWeight 1)
  have he : squareSimplexChain (X := TopCat.of (I × I)) (squareVerticalEdge s) =
      (SSet.chainComplexMap (TopCat.toSSet.map e) Zₘ).f 1 z := by
    rw [chainComplexMap_squareSimplexChain]
    rfl
  rw [he, toSSet_chainHomotopy_comm HI H e cy (fun t τ ↦ hy τ t)]
  have hc := toSSet_chainHomotopy_comm HI pointRefl toPt
    (𝟙 pointSpace) (fun _ _ ↦ rfl) 1 2 z
  rw [point_homotopy_one_eq_zero, chainComplexMap_id_apply] at hc
  rw [← hc, map_zero]

/-- The chain homotopy of a homotopy that is stationary at a corner factors through a point. -/
private theorem corner_homotopy_eq {t : I} {Y : TopCat.{0}}
    {F₀ F₁ : TopCat.of (squareEdgeSet t) ⟶ Y} (H : TopCat.Homotopy F₀ F₁) (s : I) (y : Y)
    (hy : ∀ τ, H (τ, squareEdgeCorner t s) = y) :
    (H.toSSet.chainComplexMap Zₘ).hom 0 1
        (squareSimplexChain (X := TopCat.of (squareEdgeSet t))
          (ContinuousMap.const _ (squareEdgeCorner t s))) =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const pointSpace y)))
          Zₘ).f 1
        ((pointRefl.toSSet.chainComplexMap Zₘ).hom 0 1
          (squareSimplexChain (X := pointSpace) (ContinuousMap.const _ PUnit.unit))) := by
  let pc : pointSpace ⟶ TopCat.of (squareEdgeSet t) :=
    TopCat.ofHom (ContinuousMap.const _ (squareEdgeCorner t s))
  have he : squareSimplexChain (X := TopCat.of (squareEdgeSet t))
      (ContinuousMap.const _ (squareEdgeCorner t s)) =
      (SSet.chainComplexMap (TopCat.toSSet.map pc) Zₘ).f 0
        (squareSimplexChain (X := pointSpace) (ContinuousMap.const _ PUnit.unit)) := by
    rw [chainComplexMap_squareSimplexChain]
    rfl
  rw [he]
  exact toSSet_chainHomotopy_comm pointRefl H pc
    (TopCat.ofHom (ContinuousMap.const pointSpace y)) (fun _ τ ↦ hy τ) 0 1 _

private theorem ofChains_eq_of_eq_add_d {X : TopCat.{0}} {L : Fin 2 → Set X}
    (c c' : (Cₛ X).X 2) (l l' : (labelledChains X L).X 1) (W : (polygonComplex X L).X 3)
    (h : inrX (labelledInclusion X L) 2 c - inlX (labelledInclusion X L) 1 2 rfl l -
        (inrX (labelledInclusion X L) 2 c' - inlX (labelledInclusion X L) 1 2 rfl l') =
      (polygonComplex X L).d 3 2 W) :
    PolygonClass.ofChains L c l = PolygonClass.ofChains L c' l' := by
  have hW : (polygonComplex X L).pOpcycles 2 ((polygonComplex X L).d 3 2 W) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_pOpcycles]
    rfl
  simp only [PolygonClass.ofChains]
  rw [← sub_eq_zero, ← map_sub, h, hW]

namespace LabelledSquare

private theorem polygonClass_eq_map (w : LabelledSquare L xm xp) :
    w.polygonClass = PolygonClass.ofChains (X := TopCat.of M) L
      ((𝔐 w.hom).f 2
        (squareSimplexChain (X := TopCat.of (I × I)) squareLowerTriangle -
          squareSimplexChain (X := TopCat.of (I × I)) squareUpperTriangle))
      (PolygonClass.side (X := TopCat.of M) L 0 1
          ((𝔐 (edgeHom w.toContinuousMap 0 0 w.mem_bottom)).f 1
            (squareSimplexChain (X := TopCat.of (squareEdgeSet 0)) (squareEdgePath 0))) -
        PolygonClass.side (X := TopCat.of M) L 1 1
          ((𝔐 (edgeHom w.toContinuousMap 1 1 w.mem_top)).f 1
            (squareSimplexChain (X := TopCat.of (squareEdgeSet 1)) (squareEdgePath 1)))) := by
  rw [map_sub, chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain,
    chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain]
  rfl

/-- **Homotopy invariance of the square class.** A homotopy through squares whose bottom and
top edges stay on their labels and whose vertical edges stay at the two fixed points does not
change the labelled class. -/
theorem polygonClass_eq_of_homotopy (w₀ w₁ : LabelledSquare L xm xp)
    (H : w₀.toContinuousMap.Homotopy w₁.toContinuousMap)
    (hbot : ∀ τ s, H (τ, (s, 0)) ∈ L 0) (htop : ∀ τ s, H (τ, (s, 1)) ∈ L 1)
    (hleft : ∀ τ t, H (τ, (0, t)) = xm) (hright : ∀ τ t, H (τ, (1, t)) = xp) :
    w₀.polygonClass = w₁.polygonClass := by
  let X := TopCat.of M
  let f := labelledInclusion X L
  let K := polygonComplex X L
  let Q := TopCat.of (I × I)
  let B₀ := TopCat.of (squareEdgeSet 0)
  let B₁ := TopCat.of (squareEdgeSet 1)
  let HQ : TopCat.Homotopy w₀.hom w₁.hom := H
  let HB := edgeHomotopy H 0 0 w₀.mem_bottom w₁.mem_bottom hbot
  let HT := edgeHomotopy H 1 1 w₀.mem_top w₁.mem_top htop
  let hQ := HQ.toSSet.chainComplexMap Zₘ
  let hB := HB.toSSet.chainComplexMap Zₘ
  let hT := HT.toSSet.chainComplexMap Zₘ
  let cQ : (Cₛ Q).X 2 := squareSimplexChain (X := Q) squareLowerTriangle -
    squareSimplexChain (X := Q) squareUpperTriangle
  let bQ : (Cₛ B₀).X 1 := squareSimplexChain (X := B₀) (squareEdgePath 0)
  let tQ : (Cₛ B₁).X 1 := squareSimplexChain (X := B₁) (squareEdgePath 1)
  let iB : B₀ ⟶ Q := TopCat.ofHom (ContinuousMap.subtypeVal _)
  let iT : B₁ ⟶ Q := TopCat.ofHom (ContinuousMap.subtypeVal _)
  let j₀ : TopCat.of (L 0) ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal (L 0))
  let j₁ : TopCat.of (L 1) ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal (L 1))
  -- Points of the labels at the two ends.
  have hp₀ : xp ∈ L 0 := w₀.apply_right 0 ▸ w₀.mem_bottom 1
  have hp₁ : xp ∈ L 1 := w₀.apply_right 1 ▸ w₀.mem_top 1
  have hm₀ : xm ∈ L 0 := w₀.apply_left 0 ▸ w₀.mem_bottom 0
  have hm₁ : xm ∈ L 1 := w₀.apply_left 1 ▸ w₀.mem_top 0
  let c₀p : pointSpace ⟶ TopCat.of (L 0) := TopCat.ofHom (ContinuousMap.const _ ⟨xp, hp₀⟩)
  let c₀m : pointSpace ⟶ TopCat.of (L 0) := TopCat.ofHom (ContinuousMap.const _ ⟨xm, hm₀⟩)
  let c₁p : pointSpace ⟶ TopCat.of (L 1) := TopCat.ofHom (ContinuousMap.const _ ⟨xp, hp₁⟩)
  let c₁m : pointSpace ⟶ TopCat.of (L 1) := TopCat.ofHom (ContinuousMap.const _ ⟨xm, hm₁⟩)
  -- General compatibilities.
  have hside (j : Fin 2) (n : ℕ) (y : (Cₛ (TopCat.of (L j))).X n) :
      f.f n (PolygonClass.side (X := X) L j n y) =
        (𝔐 (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))).f n y :=
    ConcreteCategory.congr_hom (PolygonClass.side_labelledInclusion (X := X) L j n) y
  have hsided (j : Fin 2) (y : (Cₛ (TopCat.of (L j))).X 2) :
      (labelledChains X L).d 2 1 (PolygonClass.side (X := X) L j 2 y) =
        PolygonClass.side (X := X) L j 1 ((Cₛ (TopCat.of (L j))).d 2 1 y) :=
    ConcreteCategory.congr_hom ((Sigma.ι (fun j ↦ Cₛ (TopCat.of (L j))) j).comm 2 1) y
  have hmapd {A Y : TopCat.{0}} (g : A ⟶ Y) (y : (Cₛ A).X 2) :
      (𝔐 g).f 1 ((Cₛ A).d 2 1 y) = (Cₛ Y).d 2 1 ((𝔐 g).f 2 y) :=
    (ConcreteCategory.congr_hom ((𝔐 g).comm 2 1) y).symm
  -- The ambient part.
  have hF : (𝔐 w₀.hom).f 2 cQ = hQ.hom 1 2 ((Cₛ Q).d 2 1 cQ) +
      (Cₛ X).d 3 2 (hQ.hom 2 3 cQ) + (𝔐 w₁.hom).f 2 cQ :=
    homotopy_apply_succ hQ 1 cQ
  have hdc : (Cₛ Q).d 2 1 cQ = (𝔐 iB).f 1 bQ - (𝔐 iT).f 1 tQ +
      (squareSimplexChain (X := Q) (squareVerticalEdge 1) -
        squareSimplexChain (X := Q) (squareVerticalEdge 0)) := by
    rw [chainComplexMap_squareSimplexChain, chainComplexMap_squareSimplexChain]
    exact d_squareTriangles
  have hv₁ : hQ.hom 1 2 (squareSimplexChain (X := Q) (squareVerticalEdge 1)) = 0 :=
    vertical_homotopy_eq_zero HQ 1 xp hright
  have hv₀ : hQ.hom 1 2 (squareSimplexChain (X := Q) (squareVerticalEdge 0)) = 0 :=
    vertical_homotopy_eq_zero HQ 0 xm hleft
  have hnB : hQ.hom 1 2 ((𝔐 iB).f 1 bQ) = (𝔐 j₀).f 2 (hB.hom 1 2 bQ) :=
    toSSet_chainHomotopy_comm HB HQ iB j₀ (fun _ _ ↦ rfl) 1 2 bQ
  have hnT : hQ.hom 1 2 ((𝔐 iT).f 1 tQ) = (𝔐 j₁).f 2 (hT.hom 1 2 tQ) :=
    toSSet_chainHomotopy_comm HT HQ iT j₁ (fun _ _ ↦ rfl) 1 2 tQ
  let Y : (labelledChains X L).X 2 := PolygonClass.side (X := X) L 0 2 (hB.hom 1 2 bQ) -
    PolygonClass.side (X := X) L 1 2 (hT.hom 1 2 tQ)
  have hY : f.f 2 Y = (𝔐 j₀).f 2 (hB.hom 1 2 bQ) - (𝔐 j₁).f 2 (hT.hom 1 2 tQ) := by
    simp only [Y, map_sub, hside]
    rfl
  have E₁ : (𝔐 w₀.hom).f 2 cQ =
      (Cₛ X).d 3 2 (hQ.hom 2 3 cQ) + f.f 2 Y + (𝔐 w₁.hom).f 2 cQ := by
    rw [hF, hdc, hY, map_add, map_sub, map_sub, hv₁, hv₀, hnB, hnT]
    abel
  -- The labelled part.
  let p := (pointRefl.toSSet.chainComplexMap Zₘ).hom 0 1
    (squareSimplexChain (X := pointSpace) (ContinuousMap.const _ PUnit.unit))
  obtain ⟨q, hq⟩ := point_d_two_one_bijective.2 p
  have hBexp : (𝔐 (edgeHom w₀.toContinuousMap 0 0 w₀.mem_bottom)).f 1 bQ =
      hB.hom 0 1 ((Cₛ B₀).d 1 0 bQ) + (Cₛ (TopCat.of (L 0))).d 2 1 (hB.hom 1 2 bQ) +
        (𝔐 (edgeHom w₁.toContinuousMap 0 0 w₁.mem_bottom)).f 1 bQ :=
    homotopy_apply_succ hB 0 bQ
  have hTexp : (𝔐 (edgeHom w₀.toContinuousMap 1 1 w₀.mem_top)).f 1 tQ =
      hT.hom 0 1 ((Cₛ B₁).d 1 0 tQ) + (Cₛ (TopCat.of (L 1))).d 2 1 (hT.hom 1 2 tQ) +
        (𝔐 (edgeHom w₁.toContinuousMap 1 1 w₁.mem_top)).f 1 tQ :=
    homotopy_apply_succ hT 0 tQ
  have hcB : hB.hom 0 1 ((Cₛ B₀).d 1 0 bQ) =
      (Cₛ (TopCat.of (L 0))).d 2 1 ((𝔐 c₀p).f 2 q - (𝔐 c₀m).f 2 q) := by
    rw [show (Cₛ B₀).d 1 0 bQ = _ from d_squareEdgePath 0, map_sub,
      corner_homotopy_eq HB 1 ⟨xp, hp₀⟩ (fun τ ↦ Subtype.ext (hright τ 0)),
      corner_homotopy_eq HB 0 ⟨xm, hm₀⟩ (fun τ ↦ Subtype.ext (hleft τ 0)), map_sub,
      ← hmapd, ← hmapd, hq]
  have hcT : hT.hom 0 1 ((Cₛ B₁).d 1 0 tQ) =
      (Cₛ (TopCat.of (L 1))).d 2 1 ((𝔐 c₁p).f 2 q - (𝔐 c₁m).f 2 q) := by
    rw [show (Cₛ B₁).d 1 0 tQ = _ from d_squareEdgePath 1, map_sub,
      corner_homotopy_eq HT 1 ⟨xp, hp₁⟩ (fun τ ↦ Subtype.ext (hright τ 1)),
      corner_homotopy_eq HT 0 ⟨xm, hm₁⟩ (fun τ ↦ Subtype.ext (hleft τ 1)), map_sub,
      ← hmapd, ← hmapd, hq]
  let Z : (labelledChains X L).X 2 :=
    PolygonClass.side (X := X) L 0 2 ((𝔐 c₀p).f 2 q - (𝔐 c₀m).f 2 q) -
      PolygonClass.side (X := X) L 1 2 ((𝔐 c₁p).f 2 q - (𝔐 c₁m).f 2 q)
  have E₃ : f.f 2 Z = 0 := by
    have ep : c₀p ≫ j₀ = c₁p ≫ j₁ := rfl
    have em : c₀m ≫ j₀ = c₁m ≫ j₁ := rfl
    simp only [Z, map_sub, hside]
    rw [chainComplexMap_comp_apply c₀p, chainComplexMap_comp_apply c₀m,
      chainComplexMap_comp_apply c₁p, chainComplexMap_comp_apply c₁m, ep, em, sub_self]
  have E₂ : PolygonClass.side (X := X) L 0 1
        ((𝔐 (edgeHom w₀.toContinuousMap 0 0 w₀.mem_bottom)).f 1 bQ) -
      PolygonClass.side (X := X) L 1 1
        ((𝔐 (edgeHom w₀.toContinuousMap 1 1 w₀.mem_top)).f 1 tQ) =
      (labelledChains X L).d 2 1 (Y + Z) +
        (PolygonClass.side (X := X) L 0 1
          ((𝔐 (edgeHom w₁.toContinuousMap 0 0 w₁.mem_bottom)).f 1 bQ) -
        PolygonClass.side (X := X) L 1 1
          ((𝔐 (edgeHom w₁.toContinuousMap 1 1 w₁.mem_top)).f 1 tQ)) := by
    rw [hBexp, hTexp, hcB, hcT]
    simp only [Y, Z, map_add, map_sub, hsided]
    abel
  -- Assemble.
  rw [polygonClass_eq_map w₀, polygonClass_eq_map w₁]
  change PolygonClass.ofChains (X := X) L ((𝔐 w₀.hom).f 2 cQ)
      (PolygonClass.side (X := X) L 0 1
          ((𝔐 (edgeHom w₀.toContinuousMap 0 0 w₀.mem_bottom)).f 1 bQ) -
        PolygonClass.side (X := X) L 1 1
          ((𝔐 (edgeHom w₀.toContinuousMap 1 1 w₀.mem_top)).f 1 tQ)) =
    PolygonClass.ofChains (X := X) L ((𝔐 w₁.hom).f 2 cQ)
      (PolygonClass.side (X := X) L 0 1
          ((𝔐 (edgeHom w₁.toContinuousMap 0 0 w₁.mem_bottom)).f 1 bQ) -
        PolygonClass.side (X := X) L 1 1
          ((𝔐 (edgeHom w₁.toContinuousMap 1 1 w₁.mem_top)).f 1 tQ))
  refine ofChains_eq_of_eq_add_d _ _ _ _
    (inrX f 3 (hQ.hom 2 3 cQ) - inlX f 2 3 rfl (-(Y + Z))) ?_
  rw [E₁, E₂, cone_d_sub_succ f 1 (hQ.hom 2 3 cQ) (-(Y + Z))]
  simp only [map_add, map_sub, map_neg, E₃, map_zero]
  simp only [f]
  abel

end LabelledSquare

end LabelledSquare

end JainFirst
