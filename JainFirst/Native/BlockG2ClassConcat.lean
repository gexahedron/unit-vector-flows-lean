module

public import JainFirst.Native.BlockG2ClassSubdivision
public import JainFirst.Native.BlockG2Classes
import all JainFirst.Native.BlockG2ClassSubdivision
import all JainFirst.Native.BlockG2Classes
import all JainFirst.StripRelativeClassSquare
import all JainFirst.RelativeEvaluation
import all JainFirst.Floer.Cards.ClassInvariant2Map

/-!
# Integral class addition for continuous strip squares

The actual universal square subdivision identity is pushed into the target
with both boundary labels retained. The two pieces and the sewn map therefore
have their genuine mapping-cone classes, not classes assigned by definition
to make addition true. Holomorphicity is unnecessary for this topological step.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open scoped unitInterval Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "SI" => unitInterval
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

variable {M : Type} [TopologicalSpace M] (L : Fin 2 → Set M)

/-- The full integral labelled class of any continuous square with the given sides. -/
def squareMapClass (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    PolygonClass (TopCat.of M) L :=
  PolygonClass.ofChains (X := TopCat.of M) L
    ((𝔐 (TopCat.ofHom F)).f 2 areaChain)
    (PolygonClass.side (X := TopCat.of M) L 0 1
        ((𝔐 (LabelledSquare.edgeHom F 0 0 h₀)).f 1 (edgeChain 0)) -
      PolygonClass.side (X := TopCat.of M) L 1 1
        ((𝔐 (LabelledSquare.edgeHom F 1 1 h₁)).f 1 (edgeChain 1)))

/-- On a native labelled square this is exactly its existing integral polygon class. -/
theorem squareMapClass_of_labelledSquare {xm xp : M} (u : LabelledSquare L xm xp) :
    squareMapClass L u.toContinuousMap u.mem_bottom u.mem_top = u.polygonClass := by
  exact u.polygonClass_eq_map.symm

/-- The actual half-square source inclusion preserves the lower boundary label. -/
theorem halfMap_lower (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (b : Bool) (s : SI) :
    (F.comp (halfSquare b)) (s, 0) ∈ L 0 := h₀ (halfInterval b s)

/-- The actual half-square source inclusion preserves the upper boundary label. -/
theorem halfMap_upper (F : C(SI × SI, M))
    (h₁ : ∀ s, F (s, 1) ∈ L 1) (b : Bool) (s : SI) :
    (F.comp (halfSquare b)) (s, 1) ∈ L 1 := h₁ (halfInterval b s)

private theorem squareMap_preserves (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    ∀ j, MapsTo F (stripSquareLabels j) (L j) := by
  intro j x hx
  rcases x with ⟨s, r⟩
  fin_cases j
  · change r = 0 at hx
    subst r
    exact h₀ s
  · change r = 1 at hx
    subst r
    exact h₁ s

private def squareClassMap (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    PolygonClass (TopCat.of (SI × SI)) stripSquareLabels ⟶
      PolygonClass (TopCat.of M) L :=
  PolygonClass.map (X := TopCat.of (SI × SI)) (Y := TopCat.of M)
    stripSquareLabels L (TopCat.ofHom F) id (squareMap_preserves L F h₀ h₁)

private theorem squareClassMap_subdivision (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    squareClassMap L F h₀ h₁ squareSubdivisionClass = squareMapClass L F h₀ h₁ -
      squareMapClass L (F.comp (halfSquare false))
        (halfMap_lower L F h₀ false) (halfMap_upper L F h₁ false) -
      squareMapClass L (F.comp (halfSquare true))
        (halfMap_lower L F h₀ true) (halfMap_upper L F h₁ true) := by
  unfold squareClassMap squareSubdivisionClass squareMapClass
  rw [PolygonClass.map_ofChains]
  simp only [map_add, map_neg, PolygonClass.labelledMap_side
    (X := TopCat.of (SI × SI)) (Y := TopCat.of M)]
  simp only [subdivisionAmbientChain, subdivisionEdgeChain, areaChain, edgeChain,
    halfChain, halfEdgeChain, map_sub,
    chainComplexMap_squareSimplexChain]
  simp only [PolygonClass.ofChains, map_sub, map_add, map_neg,
    PolygonClass.labelRestriction, LabelledSquare.edgeHom, id_eq]
  -- The boundary-map atoms agree after unfolding their continuous-map wrappers.
  set_option warn.abelTransparency false in
    abel!

/-- Cutting an actual continuous boundary-preserving square into its two half-squares
adds its full integral labelled class. No analytic or class-conservation premise occurs. -/
theorem squareMapClass_subdivision (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L 0) (h₁ : ∀ s, F (s, 1) ∈ L 1) :
    squareMapClass L F h₀ h₁ =
      squareMapClass L (F.comp (halfSquare false))
        (halfMap_lower L F h₀ false) (halfMap_upper L F h₁ false) +
      squareMapClass L (F.comp (halfSquare true))
        (halfMap_lower L F h₀ true) (halfMap_upper L F h₁ true) := by
  have hc := congrArg (fun c ↦ squareClassMap L F h₀ h₁ c) squareSubdivisionClass_eq_zero
  rw [map_zero, squareClassMap_subdivision] at hc
  apply sub_eq_zero.mp
  simpa only [sub_add_eq_sub_sub] using hc

private def labelledSquarePath {xm xp : M} (u : LabelledSquare L xm xp) :
    Path (ContinuousMap.const SI xm) (ContinuousMap.const SI xp) where
  toContinuousMap := u.toContinuousMap.curry
  source' := by ext r; exact u.apply_left r
  target' := by ext r; exact u.apply_right r

private def concatSquareMap {xm p xp : M} (u : LabelledSquare L xm p)
    (v : LabelledSquare L p xp) : C(SI × SI, M) :=
  ((labelledSquarePath L u).trans (labelledSquarePath L v)).toContinuousMap.uncurry

/-- The actual continuous concatenation of two labelled squares with matching constant ends. -/
def squareConcat {xm p xp : M} (u : LabelledSquare L xm p) (v : LabelledSquare L p xp) :
    LabelledSquare L xm xp where
  toContinuousMap := concatSquareMap L u v
  mem_bottom s := by
    change (((labelledSquarePath L u).trans (labelledSquarePath L v)) s) 0 ∈ L 0
    rw [Path.trans_apply]
    split_ifs
    · exact u.mem_bottom _
    · exact v.mem_bottom _
  mem_top s := by
    change (((labelledSquarePath L u).trans (labelledSquarePath L v)) s) 1 ∈ L 1
    rw [Path.trans_apply]
    split_ifs
    · exact u.mem_top _
    · exact v.mem_top _
  apply_left r := by
    change (((labelledSquarePath L u).trans (labelledSquarePath L v)) 0) r = _
    rw [Path.source]
    rfl
  apply_right r := by
    change (((labelledSquarePath L u).trans (labelledSquarePath L v)) 1) r = _
    rw [Path.target]
    rfl

/-- The first source half of the sewn square is the entire first actual square. -/
theorem squareConcat_comp_half_false {xm p xp : M}
    (u : LabelledSquare L xm p) (v : LabelledSquare L p xp) :
    (squareConcat L u v).toContinuousMap.comp (halfSquare false) = u.toContinuousMap := by
  apply ContinuousMap.ext
  rintro ⟨s, t⟩
  change (((labelledSquarePath L u).trans (labelledSquarePath L v))
    (halfInterval false s)) t = (labelledSquarePath L u s) t
  have hhalf : (halfInterval false s : ℝ) ≤ 1 / 2 := by
    change (s : ℝ) / 2 ≤ 1 / 2
    linarith [s.property.2]
  have he := congrArg (fun f : C(SI, M) ↦ f t)
    (Path.extend_trans_of_le_half (labelledSquarePath L u) (labelledSquarePath L v) hhalf)
  rw [Path.extend_apply _ (halfInterval false s).property] at he
  have hparam : 2 * (halfInterval false s : ℝ) = (s : ℝ) := by
    change 2 * ((s : ℝ) / 2) = (s : ℝ)
    ring
  rw [hparam, Path.extend_apply _ s.property] at he
  exact he

/-- The second source half is the entire second square, including the matching seam. -/
theorem squareConcat_comp_half_true {xm p xp : M}
    (u : LabelledSquare L xm p) (v : LabelledSquare L p xp) :
    (squareConcat L u v).toContinuousMap.comp (halfSquare true) = v.toContinuousMap := by
  apply ContinuousMap.ext
  rintro ⟨s, t⟩
  change (((labelledSquarePath L u).trans (labelledSquarePath L v))
    (halfInterval true s)) t = (labelledSquarePath L v s) t
  have hhalf : 1 / 2 ≤ (halfInterval true s : ℝ) := by
    change 1 / 2 ≤ ((s : ℝ) + 1) / 2
    linarith [s.property.1]
  have he := congrArg (fun f : C(SI, M) ↦ f t)
    (Path.extend_trans_of_half_le (labelledSquarePath L u) (labelledSquarePath L v) hhalf)
  rw [Path.extend_apply _ (halfInterval true s).property] at he
  have hparam : 2 * (halfInterval true s : ℝ) - 1 = (s : ℝ) := by
    change 2 * (((s : ℝ) + 1) / 2) - 1 = (s : ℝ)
    ring
  rw [hparam, Path.extend_apply _ s.property] at he
  exact he

private theorem squareMapClass_congr {F G : C(SI × SI, M)}
    {h₀ : ∀ s, F (s, 0) ∈ L 0} {h₁ : ∀ s, F (s, 1) ∈ L 1}
    {k₀ : ∀ s, G (s, 0) ∈ L 0} {k₁ : ∀ s, G (s, 1) ∈ L 1} (h : F = G) :
    squareMapClass L F h₀ h₁ = squareMapClass L G k₀ k₁ := by
  subst G
  rfl

/-- The actual sewn square has the sum of the full integral classes of its two pieces. -/
theorem squareConcat_polygonClass {xm p xp : M}
    (u : LabelledSquare L xm p) (v : LabelledSquare L p xp) :
    (squareConcat L u v).polygonClass = u.polygonClass + v.polygonClass := by
  let F := (squareConcat L u v).toContinuousMap
  have h := squareMapClass_subdivision L F (squareConcat L u v).mem_bottom
    (squareConcat L u v).mem_top
  have hleft : squareMapClass L (F.comp (halfSquare false))
      (halfMap_lower L F (squareConcat L u v).mem_bottom false)
      (halfMap_upper L F (squareConcat L u v).mem_top false) =
      squareMapClass L u.toContinuousMap u.mem_bottom u.mem_top :=
    squareMapClass_congr L (squareConcat_comp_half_false L u v)
  have hright : squareMapClass L (F.comp (halfSquare true))
      (halfMap_lower L F (squareConcat L u v).mem_bottom true)
      (halfMap_upper L F (squareConcat L u v).mem_top true) =
      squareMapClass L v.toContinuousMap v.mem_bottom v.mem_top :=
    squareMapClass_congr L (squareConcat_comp_half_true L u v)
  rw [hleft, hright, squareMapClass_of_labelledSquare, squareMapClass_of_labelledSquare,
    squareMapClass_of_labelledSquare] at h
  exact h

section Block

open JainFirst.Floer JainFirst.Floer.V4 Slice.Block

variable {t : ℝ} {input middle output : Chord t}

/-- The actual compactified concatenation map of a broken native block strip. -/
def nativeConcatenationMap (u : NativeInterface.Strip middle output)
    (v : NativeInterface.Strip input middle) : C(SI × SI, Fin 3 → UnitSphere) :=
  (squareConcat (labels t) (nativeSquare u) (nativeSquare v)).toContinuousMap

/-- Its actual integral labelled class, retaining both strip boundary labels. -/
def nativeConcatenationClass (u : NativeInterface.Strip middle output)
    (v : NativeInterface.Strip input middle) : BlockG.StripRelativeClass t :=
  classRelabel t (squareConcat (labels t) (nativeSquare u) (nativeSquare v)).polygonClass

/-- Genuine continuous concatenation adds the original native integral strip classes. -/
theorem nativeConcatenationClass_eq_add (u : NativeInterface.Strip middle output)
    (v : NativeInterface.Strip input middle) :
    nativeConcatenationClass u v = u.polygonClass + v.polygonClass := by
  unfold nativeConcatenationClass
  rw [squareConcat_polygonClass, map_add, classRelabel_nativeSquare, classRelabel_nativeSquare]

/-- A boundary-preserving surgery homotopy to the actual concatenation proves the exact
integral smoothing class sum. Constructing this homotopy for analytic gluing is separate. -/
theorem polygonClass_eq_add_of_surgery (u : NativeInterface.Strip middle output)
    (v : NativeInterface.Strip input middle) (w : NativeInterface.Strip input output)
    (H : w.map.Homotopy (nativeConcatenationMap u v))
    (h₀ : ∀ τ s, H (τ, (s, 0)) ∈ TiltedTorus.vertexTorus t)
    (h₁ : ∀ τ s, H (τ, (s, 1)) ∈ trine)
    (hleft : ∀ τ r, H (τ, (0, r)) = output.val chordStart)
    (hright : ∀ τ r, H (τ, (1, r)) = input.val chordStart) :
    w.polygonClass = u.polygonClass + v.polygonClass := by
  have heq := LabelledSquare.polygonClass_eq_of_homotopy (nativeSquare w)
    (squareConcat (labels t) (nativeSquare u) (nativeSquare v)) H h₀ h₁ hleft hright
  have hclass := congrArg (fun c ↦ classRelabel t c) heq
  rw [classRelabel_nativeSquare] at hclass
  exact hclass.trans (nativeConcatenationClass_eq_add u v)

end Block

end JainFirst.Native.BlockG2
