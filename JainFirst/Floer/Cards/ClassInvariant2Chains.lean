module

public import JainFirst.Floer.PolygonFilling
public import JainFirst.StripRelativeClassSquare
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.StripClass
import all JainFirst.StripRelativeClassSquare
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Faces of the coned polygon chain

The three faces of `boundarySector` are its boundary arc and its two radial edges.
Consequently radial edges cancel when boundary arcs are arranged in a closed cyclic list.
These identities concern the actual singular chains used by `FilledPolygon`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Simplicial Topology

namespace JainFirst.Floer

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

/-- The radial singular edge from the origin to a point of the boundary circle. -/
def radialEdge (z : discBoundary) : C(StdSimplex ℝ (Fin 2), closedDisc) :=
  ⟨fun s ↦ ⟨(s.weights 1 : ℂ) * (z : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (s.weights_nonneg 1), mem_sphere_zero_iff_norm.mp z.property, mul_one]
      exact s.weights_apply_le_one 1⟩,
    (by fun_prop : Continuous fun s : StdSimplex ℝ (Fin 2) ↦
      (s.weights 1 : ℂ) * (z : ℂ)).subtype_mk _⟩

private theorem face_weight {i k : Fin 3} {j : Fin 2} (h : i.succAbove j = k)
    (s : StdSimplex ℝ (Fin 2)) : (simplexFace i s).weights k = s.weights j :=
  StdSimplex.weights_map_succAbove_of_eq h s

private theorem face_weight_self (i : Fin 3) (s : StdSimplex ℝ (Fin 2)) :
    (simplexFace i s).weights i = 0 :=
  StdSimplex.weights_map_succAbove_self i s

private theorem one_sub_weight_zero (s : StdSimplex ℝ (Fin 2)) :
    1 - s.weights 0 = s.weights 1 := by
  linarith [s.total_fin_two]

private theorem chordParameter_coe (t : ChordInterval) : chordParameter (t : ℝ) = t := by
  exact projIcc_of_mem zero_le_one t.property

/-- The face opposite the cone vertex is the original oriented boundary arc. -/
theorem boundarySector_face_zero (a : C(ChordInterval, discBoundary)) :
    (boundarySector a).comp (simplexFace 0) =
      boundaryInclusion.comp (a.comp orientedEdge) := by
  ext s
  change ((radius (simplexFace 0 s) : ℝ) : ℂ) *
    (a (chordParameter ((simplexFace 0 s).weights 2 / radius (simplexFace 0 s))) : ℂ) = _
  have hr : radius (simplexFace 0 s) = 1 := by
    rw [radius, face_weight_self, sub_zero]
  rw [hr, Complex.ofReal_one, one_mul, div_one,
    face_weight (show (0 : Fin 3).succAbove 1 = 2 from rfl)]
  change (a (chordParameter (orientedEdge s : ℝ)) : ℂ) = (a (orientedEdge s) : ℂ)
  rw [chordParameter_coe]

/-- The face opposite the initial arc vertex is the radial edge to its terminal point. -/
theorem boundarySector_face_one (a : C(ChordInterval, discBoundary)) :
    (boundarySector a).comp (simplexFace 1) = radialEdge (a 1) := by
  ext s
  have hr : radius (simplexFace 1 s) = s.weights 1 := by
    rw [radius, face_weight (show (1 : Fin 3).succAbove 0 = 0 from rfl),
      one_sub_weight_zero]
  change (radius (simplexFace 1 s) : ℂ) *
    (a (chordParameter ((simplexFace 1 s).weights 2 / radius (simplexFace 1 s))) : ℂ) =
      (s.weights 1 : ℂ) * (a 1 : ℂ)
  rw [hr, face_weight (show (1 : Fin 3).succAbove 1 = 2 from rfl)]
  by_cases hs : s.weights 1 = 0
  · simp [hs]
  · rw [div_self hs]
    congr 2
    exact congrArg a (chordParameter_coe 1)

/-- The face opposite the terminal arc vertex is the radial edge to its initial point. -/
theorem boundarySector_face_two (a : C(ChordInterval, discBoundary)) :
    (boundarySector a).comp (simplexFace 2) = radialEdge (a 0) := by
  ext s
  have hr : radius (simplexFace 2 s) = s.weights 1 := by
    rw [radius, face_weight (show (2 : Fin 3).succAbove 0 = 0 from rfl),
      one_sub_weight_zero]
  change (radius (simplexFace 2 s) : ℂ) *
    (a (chordParameter ((simplexFace 2 s).weights 2 / radius (simplexFace 2 s))) : ℂ) =
      (s.weights 1 : ℂ) * (a 0 : ℂ)
  rw [hr, face_weight_self, zero_div]
  congr 2
  exact congrArg a (chordParameter_coe 0)

/-- The boundary of a coned boundary arc, with its actual singular parametrizations. -/
theorem d_simplexChain_boundarySector (a : C(ChordInterval, discBoundary)) :
    (Cₛ closedDisc).d 2 1 (simplexChain (boundarySector a)) =
      simplexChain (boundaryInclusion.comp (a.comp orientedEdge)) -
        simplexChain (radialEdge (a 1)) + simplexChain (radialEdge (a 0)) := by
  change (Cₛ closedDisc).d 2 1 (squareSimplexChain (boundarySector a)) = _
  rw [d_squareSimplexChain_two, boundarySector_face_zero, boundarySector_face_one,
    boundarySector_face_two]
  rfl

private theorem orientedEdge_face_zero :
    orientedEdge.comp (simplexFace 0) = ContinuousMap.const _ 1 := by
  ext s
  change (simplexFace 0 s).weights 1 = (1 : ℝ)
  exact (StdSimplex.weights_map_succAbove_of_eq
    (show (0 : Fin 2).succAbove 0 = 1 from rfl) s).trans (by simp)

private theorem orientedEdge_face_one :
    orientedEdge.comp (simplexFace 1) = ContinuousMap.const _ 0 := by
  ext s
  exact StdSimplex.weights_map_succAbove_self 1 s

/-- The boundary of a parametrized edge is its terminal point minus its initial point. -/
theorem d_simplexChain_path {Y : Type} [TopologicalSpace Y] (a : C(ChordInterval, Y)) :
    (Cₛ Y).d 1 0 (simplexChain (a.comp orientedEdge)) =
      simplexChain (ContinuousMap.const _ (a 1)) -
        simplexChain (ContinuousMap.const _ (a 0)) := by
  change (Cₛ Y).d 1 0 (squareSimplexChain (a.comp orientedEdge)) = _
  rw [d_squareSimplexChain_one, ContinuousMap.comp_assoc, orientedEdge_face_zero,
    ContinuousMap.comp_assoc, orientedEdge_face_one]
  rfl

/-- The initial point of an angular boundary arc. -/
theorem boundaryArc_zero (a b : ℝ) :
    (boundaryArc a b 0 : ℂ) = Complex.exp ((a : ℂ) * Complex.I) := by
  simp [boundaryArc]

/-- The terminal point of an angular boundary arc. -/
theorem boundaryArc_one (a b : ℝ) :
    (boundaryArc a b 1 : ℂ) = Complex.exp ((b : ℂ) * Complex.I) := by
  simp [boundaryArc]

/-- Coning a cyclically ordered list of arcs has precisely that list as boundary. The
permutation formulation includes the one-arc case. -/
theorem d_sum_boundarySector {κ : Type} [Fintype κ] (a : κ → C(ChordInterval, discBoundary))
    (σ : Equiv.Perm κ) (ha : ∀ i, a i 1 = a (σ i) 0) :
    (Cₛ closedDisc).d 2 1 (∑ i, simplexChain (boundarySector (a i))) =
      ∑ i, simplexChain (boundaryInclusion.comp ((a i).comp orientedEdge)) := by
  classical
  simp only [map_sum, d_simplexChain_boundarySector, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ha]
  have hsum : (∑ i, simplexChain (radialEdge (a (σ i) 0))) =
      ∑ i, simplexChain (radialEdge (a i 0)) :=
    Equiv.sum_comp σ (fun i ↦ simplexChain (radialEdge (a i 0)))
  rw [hsum]
  abel

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}

/-- The terminal point of a labelled side is the initial point of its end interval. -/
theorem PolygonExpansion.sideArc_one (P : PolygonExpansion D) (i : Fin (n + 1)) :
    P.sideArc i 1 = boundaryArc (P.beginAngle i) (P.endAngle i) 0 := by
  apply Subtype.ext
  rw [PolygonExpansion.sideArc, boundaryArc_one, boundaryArc_zero]

private theorem exp_sub_two_pi (a : ℝ) :
    Complex.exp (((a - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) := by
  rw [show (((a - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
    (a : ℂ) * Complex.I - (2 * Real.pi : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- The initial point of a labelled side is the terminal point of the preceding end
interval, including the wrapped side before the output. -/
theorem PolygonExpansion.sideArc_zero (P : PolygonExpansion D) (i : Fin (n + 1)) :
    P.sideArc i 0 =
      boundaryArc (P.beginAngle ((finRotate (n + 1)).symm i))
        (P.endAngle ((finRotate (n + 1)).symm i)) 1 := by
  apply Subtype.ext
  rw [PolygonExpansion.sideArc, boundaryArc_zero, boundaryArc_one]
  by_cases hi : i = 0
  · subst i
    have hrot : (finRotate (n + 1)).symm 0 = Fin.last n :=
      (finRotate (n + 1)).symm_apply_eq.mpr finRotate_last.symm
    simp only [Fin.val_zero, ↓reduceIte, hrot]
    exact exp_sub_two_pi _
  · have hiv : i.val ≠ 0 := Fin.val_ne_zero_iff.mpr hi
    simp only [hiv, ↓reduceIte]
    have hrot : (⟨i.val - 1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩ : Fin (n + 1)) =
        (finRotate (n + 1)).symm i := by
      apply Fin.ext
      exact (coe_finRotate_symm_of_ne_zero hi).symm
    rw [hrot]

/-- The coned fundamental two-chain used by the expanded polygon, before pushforward. -/
def PolygonExpansion.fundamentalChain (P : PolygonExpansion D) : (Cₛ closedDisc).X 2 :=
  ∑ i, (simplexChain (boundarySector (P.sideArc i)) +
    simplexChain (boundarySector (boundaryArc (P.beginAngle i) (P.endAngle i))))

/-- The boundary of the actual polygon chain is the sum of its labelled sides and end
intervals. All radial edges cancel as singular chains. -/
theorem PolygonExpansion.d_fundamentalChain (P : PolygonExpansion D) :
    (Cₛ closedDisc).d 2 1 P.fundamentalChain =
      ∑ i, (simplexChain (boundaryInclusion.comp ((P.sideArc i).comp orientedEdge)) +
        simplexChain (boundaryInclusion.comp
          ((boundaryArc (P.beginAngle i) (P.endAngle i)).comp orientedEdge))) := by
  classical
  simp only [PolygonExpansion.fundamentalChain, map_sum, map_add,
    d_simplexChain_boundarySector, P.sideArc_one, P.sideArc_zero]
  have hsum := Equiv.sum_comp (finRotate (n + 1)).symm (fun i ↦
    simplexChain (radialEdge (boundaryArc (P.beginAngle i) (P.endAngle i) 1)))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum]
  abel

/-- The ambient chain of a filled polygon is the pushforward of the expanded source's
coned fundamental chain. -/
theorem FilledPolygon.ambientChain_eq_map {P : PolygonExpansion D}
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}
    (u : FilledPolygon P L chord) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom u.map)) Zₘ).f 2
        P.fundamentalChain =
      ∑ i, (simplexChain (u.map.comp (boundarySector (P.sideArc i))) +
        simplexChain (u.map.comp
          (boundarySector (boundaryArc (P.beginAngle i) (P.endAngle i))))) := by
  simp only [PolygonExpansion.fundamentalChain, map_sum, map_add]
  change (∑ i, (_ + _)) = _
  apply Finset.sum_congr rfl
  intro i _
  congr 1 <;> apply chainComplexMap_squareSimplexChain

end JainFirst.Floer
