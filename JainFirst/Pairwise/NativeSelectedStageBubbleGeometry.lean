module

public import JainFirst.Pairwise.NativeSelectedStageBubbleClasses
public import JainFirst.Pairwise.GraphVertexNativeStableArea
public import JainFirst.Floer.GraphStageSphereArea

/-!
# Actual disc and sphere costs on the two original stage boundaries

The components below are the existing `StableDiscComponent` objects, carrying
their original physical maps and full integral relative classes. Each may use
its own tame frozen target structure. Both physical labels use the original
native determinant Maslov. Disc and sphere positivity give costs at least two
and four, respectively, in the same normalization as the retained strip index.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphCoefficients
open GraphCoefficients.NativeVertexArea GraphCoefficients.NativeStageArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "labels" s:max => stripLabels G.vertexConstraint (edgeStage s)

variable {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
  (Dart E → UnitSphere)}

/-- Nonconstancy is tested on the original component source. -/
def nativeSelectedStageBubbleNonconstant {s : Finset E} {side : Bool}
    (c : StableDiscComponent (I := Iₛ) ((labels s) side) J) : Prop :=
  match c with
  | .disc d => d.val.Nonconstant
  | .sphere u => ∃ x y, u.val x ≠ u.val y

/-- The area of either existing component type is pi times the native
determinant of its unchanged full relative class. -/
theorem nativeSelectedStageBubbleComponent_area (s : Finset E) (side : Bool)
    (c : StableDiscComponent (I := Iₛ) ((labels s) side) J) :
    c.area σ = Real.pi *
      (nativeSelectedStageBoundaryMaslov G φ s side c.relClass : ℝ) := by
  cases side with
  | false =>
    rw [graphVertexNativeComponent_area_eq_relativeArea G φ,
      nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees]
    change (2 * Real.pi) * ((∑ e : E, vertexDegrees G φ c.relClass e : ℤ) : ℝ) =
      Real.pi * (mixedStageDiscMaslov G φ none c.relClass : ℝ)
    rw [mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees]
    push_cast
    ring
  | true =>
    exact (NativeGraphStage.component_area_eq_relativeArea s c).trans
      (NativeGraphStage.relativeArea_eq_pi_mul_maslov G φ s c.relClass)

omit [Fintype V] [DecidableEq E] in
private theorem bubbleSphere_area_zero_of_constant (u : HolomorphicSphere (I := Iₛ) J)
    (h : ∀ x y, u.val x = u.val y) : u.area σ = 0 := by
  have hconst : (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) = fun _ ↦ u.val OnePoint.infty :=
    funext fun w ↦ h _ _
  rw [HolomorphicSphere.area, hconst]
  calc
    _ = ∫ _ : ℂ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [boundaryAreaDensity, mfderivWithin_const]
      exact SmoothBundleForm.eval₂_zero_left σ (u.val OnePoint.infty) 0
    _ = 0 := by simp

omit [Fintype V] [DecidableEq E] in
/-- Physical component areas are nonnegative for each component's own
tame frozen target structure, including constant sphere components. -/
theorem nativeSelectedStageBubbleComponent_area_nonneg (s : Finset E) (side : Bool)
    (hJ : (σ).Tames J) (c : StableDiscComponent (I := Iₛ) ((labels s) side) J) :
    0 ≤ c.area σ := by
  cases c with
  | disc d => exact d.area_nonneg hJ
  | sphere u =>
    change 0 ≤ u.area σ
    by_cases hn : ∃ x y, u.val x ≠ u.val y
    · exact (JainFirst.Unconditional.CrossBlock.holomorphicSphere_area_pos u hJ hn).le
    · push Not at hn
      rw [bubbleSphere_area_zero_of_constant u hn]

/-- Every original physical component has nonnegative native determinant
Maslov index. This is derived from integration, not required as an input. -/
theorem nativeSelectedStageBubbleComponent_maslov_nonneg (s : Finset E) (side : Bool)
    (hJ : (σ).Tames J) (c : StableDiscComponent (I := Iₛ) ((labels s) side) J) :
    0 ≤ nativeSelectedStageBoundaryMaslov G φ s side c.relClass := by
  have ha := nativeSelectedStageBubbleComponent_area_nonneg G s side hJ c
  rw [nativeSelectedStageBubbleComponent_area G φ] at ha
  have hr : (0 : ℝ) ≤ (nativeSelectedStageBoundaryMaslov G φ s side c.relClass : ℝ) :=
    nonneg_of_mul_nonneg_right ha Real.pi_pos
  exact_mod_cast hr

/-- A nonconstant sphere costs at least four in exactly the native
determinant normalization used by the original retained strip derivative. -/
theorem nativeSelectedStageBubbleSphere_four_le_maslov (s : Finset E) (side : Bool)
    (hJ : (σ).Tames J) (u : HolomorphicSphere (I := Iₛ) J)
    (hu : ∃ x y, u.val x ≠ u.val y) :
    4 ≤ nativeSelectedStageBoundaryMaslov G φ s side
      (StableDiscComponent.sphere (L := (labels s) side) u).relClass := by
  have ha := graphStageSphere_four_pi_le_area_of_tame hJ u hu
  have harea := nativeSelectedStageBubbleComponent_area G φ s side
    (StableDiscComponent.sphere (L := (labels s) side) u)
  change u.area σ = _ at harea
  rw [harea] at ha
  have hr : (4 : ℝ) ≤ (nativeSelectedStageBoundaryMaslov G φ s side
      (StableDiscComponent.sphere (L := (labels s) side) u).relClass : ℝ) := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hr

/-- Every nonconstant original component costs at least two; the sphere
case has the stronger four-unit bound. -/
theorem nativeSelectedStageBubbleComponent_two_le_maslov (s : Finset E) (side : Bool)
    (hJ : (σ).Tames J) (c : StableDiscComponent (I := Iₛ) ((labels s) side) J)
    (hc : nativeSelectedStageBubbleNonconstant G c) :
    2 ≤ nativeSelectedStageBoundaryMaslov G φ s side c.relClass := by
  cases c with
  | disc d =>
    cases side with
    | false => exact graphVertexNativeMaslov_two_le_of_nonconstant G φ hJ d hc
    | true => exact NativeGraphStage.two_le_disc_maslov G φ s hJ d hc
  | sphere u =>
    exact (by norm_num : (2 : ℤ) ≤ 4).trans
      (nativeSelectedStageBubbleSphere_four_le_maslov G φ s side hJ u hc)

/-- A constant original component has zero determinant Maslov index;
this includes sphere ghosts and uses their actual physical area. -/
theorem nativeSelectedStageBubbleComponent_maslov_zero_of_constant
    (s : Finset E) (side : Bool)
    (c : StableDiscComponent (I := Iₛ) ((labels s) side) J)
    (hc : ¬ nativeSelectedStageBubbleNonconstant G c) :
    nativeSelectedStageBoundaryMaslov G φ s side c.relClass = 0 := by
  cases c with
  | disc d =>
    have hzero := disc_relClass_eq_zero_of_not_nonconstant d.val hc
    cases side <;> simp only [StableDiscComponent.relClass,
      nativeSelectedStageBoundaryMaslov, hzero, map_zero]
  | sphere u =>
    have hconst : ∀ x y, u.val x = u.val y := by
      simpa only [nativeSelectedStageBubbleNonconstant, not_exists, not_not] using hc
    have ha := nativeSelectedStageBubbleComponent_area G φ s side
      (StableDiscComponent.sphere (L := (labels s) side) u)
    change u.area σ = _ at ha
    rw [bubbleSphere_area_zero_of_constant u hconst] at ha
    have hm : (nativeSelectedStageBoundaryMaslov G φ s side
        (StableDiscComponent.sphere (L := (labels s) side) u).relClass : ℝ) = 0 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hm

/-- Zero native determinant Maslov is equivalent to constancy on the
original component source, under its own tame structure. -/
theorem nativeSelectedStageBubbleComponent_maslov_zero_iff_constant
    (s : Finset E) (side : Bool) (hJ : (σ).Tames J)
    (c : StableDiscComponent (I := Iₛ) ((labels s) side) J) :
    nativeSelectedStageBoundaryMaslov G φ s side c.relClass = 0 ↔
      ¬ nativeSelectedStageBubbleNonconstant G c := by
  constructor
  · intro hm hc
    have h := nativeSelectedStageBubbleComponent_two_le_maslov G φ s side hJ c hc
    omega
  · exact nativeSelectedStageBubbleComponent_maslov_zero_of_constant G φ s side c

/-- An actual component of native determinant Maslov two is a nonconstant
disc on its original physical side, never a sphere. -/
theorem nativeSelectedStageBubbleComponent_maslov_two_is_disc
    (s : Finset E) (side : Bool) (hJ : (σ).Tames J)
    (c : StableDiscComponent (I := Iₛ) ((labels s) side) J)
    (hm : nativeSelectedStageBoundaryMaslov G φ s side c.relClass = 2) :
    ∃ d : HolomorphicDisc Iₛ ((labels s) side) J,
      c = .disc d ∧ d.val.Nonconstant := by
  have hn : nativeSelectedStageBubbleNonconstant G c := by
    by_contra hc
    have hz := nativeSelectedStageBubbleComponent_maslov_zero_of_constant G φ s side c hc
    omega
  cases c with
  | disc d => exact ⟨d, rfl, hn⟩
  | sphere u =>
    have h := nativeSelectedStageBubbleSphere_four_le_maslov G φ s side hJ u hn
    omega

end JainFirst.Pairwise
