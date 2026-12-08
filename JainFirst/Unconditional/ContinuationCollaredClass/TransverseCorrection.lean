module

public import JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.SignedSquareClassCore

/-!
# The full-end correction for transverse smoothing

A transverse reparametrization fixes the labelled horizontal sides, but
changes both complete vertical paths.  Its signed relative class therefore
has two explicit end correction squares.  This identity is proved in the
contractible source square and then pushed forward along the original map.
It does not replace full-path equality by equality of endpoint labels.
-/

@[expose] public noncomputable section

open CategoryTheory Set

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => ChordInterval × ChordInterval

/-- Change only the transverse parameter of the same square. -/
def squareTransverseReparam (r : C(ChordInterval, ChordInterval)) : C(Square, Square) :=
  ⟨fun q ↦ (q.1, r q.2), continuous_fst.prodMk (r.continuous.comp continuous_snd)⟩

/-- The actual two-parameter deformation of one full vertical path. -/
def squareEndParameterHomotopy (H : C(Square, ChordInterval))
    (s : ChordInterval) : C(Square, Square) :=
  ⟨fun q ↦ (s, H q), continuous_const.prodMk H.continuous⟩

private theorem source_transverse_correction
    (r : C(ChordInterval, ChordInterval)) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (H : C(Square, ChordInterval))
    (hStart : ∀ t, H (0, t) = t) (hFinish : ∀ t, H (1, t) = r t)
    (hLower : ∀ τ, H (τ, 0) = 0) (hUpper : ∀ τ, H (τ, 1) = 1) :
    signedSquareClass squareHorizontalSide false true (squareTransverseReparam r)
        (fun _ ↦ hr₀) (fun _ ↦ hr₁) =
      signedSquareClass squareHorizontalSide false true (ContinuousMap.id Square)
          (fun _ ↦ rfl) (fun _ ↦ rfl) +
        signedSquareClass squareHorizontalSide false true (squareEndParameterHomotopy H 1)
          hLower hUpper -
        signedSquareClass squareHorizontalSide false true (squareEndParameterHomotopy H 0)
          hLower hUpper := by
  apply polygonClass_boundary_injective_of_contractibleSpace
  simp only [map_add, map_sub, signedSquareClass_boundary, signedSquareEnd,
    signedSquareSide, squareTransverseReparam, squareEndParameterHomotopy,
    ContinuousMap.coe_mk, ContinuousMap.id_apply, hStart, hFinish, hLower, hUpper,
    hr₀, hr₁, map_sub, sub_self, map_zero, add_zero]
  simp only [sub_eq_add_neg]
  abel

variable {Y O : Type} [TopologicalSpace Y]

/-- Exact relative-class comparison under transverse smoothing.  The
right full-end correction is added and the left full-end correction is
subtracted; neither is discarded even when its two labels agree. -/
theorem signedSquareClass_transverse_reparam_correction
    (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (r : C(ChordInterval, ChordInterval)) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (H : C(Square, ChordInterval))
    (hStart : ∀ t, H (0, t) = t) (hFinish : ∀ t, H (1, t) = r t)
    (hLower : ∀ τ, H (τ, 0) = 0) (hUpper : ∀ τ, H (τ, 1) = 1) :
    signedSquareClass L a b (F.comp (squareTransverseReparam r))
        (fun s ↦ by simpa only [ContinuousMap.comp_apply, squareTransverseReparam,
          ContinuousMap.coe_mk, hr₀] using hF₀ s)
        (fun s ↦ by simpa only [ContinuousMap.comp_apply, squareTransverseReparam,
          ContinuousMap.coe_mk, hr₁] using hF₁ s) =
      signedSquareClass L a b F hF₀ hF₁ +
        signedSquareClass L a b (F.comp (squareEndParameterHomotopy H 1))
          (fun τ ↦ by simpa only [ContinuousMap.comp_apply, squareEndParameterHomotopy,
            ContinuousMap.coe_mk, hLower] using hF₀ 1)
          (fun τ ↦ by simpa only [ContinuousMap.comp_apply, squareEndParameterHomotopy,
            ContinuousMap.coe_mk, hUpper] using hF₁ 1) -
        signedSquareClass L a b (F.comp (squareEndParameterHomotopy H 0))
          (fun τ ↦ by simpa only [ContinuousMap.comp_apply, squareEndParameterHomotopy,
            ContinuousMap.coe_mk, hLower] using hF₀ 0)
          (fun τ ↦ by simpa only [ContinuousMap.comp_apply, squareEndParameterHomotopy,
            ContinuousMap.coe_mk, hUpper] using hF₁ 0) := by
  let labels : Bool → O := Bool.rec a b
  have hF (i : Bool) : MapsTo (TopCat.ofHom F) (squareHorizontalSide i) (L (labels i)) := by
    rintro ⟨s, t⟩ ht
    cases i
    · change t = 0 at ht
      subst t
      exact hF₀ s
    · change t = 1 at ht
      subst t
      exact hF₁ s
  have h := congrArg
    (fun c : PolygonClass (TopCat.of Square) squareHorizontalSide ↦
      PolygonClass.map squareHorizontalSide L (TopCat.ofHom F) labels hF c)
    (source_transverse_correction r hr₀ hr₁ H hStart hFinish hLower hUpper)
  rw [map_sub, map_add, signedSquareClass_map, signedSquareClass_map,
    signedSquareClass_map, signedSquareClass_map] at h
  exact h

private theorem signedClass_congr
    (L : O → Set Y) (a b : O) {F G : C(Square, Y)} (h : F = G)
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b) :
    signedSquareClass L a b F hF₀ hF₁ = signedSquareClass L a b G hG₀ hG₁ := by
  subst G
  rfl

/-- For two squares with the same full ordered ends, the explicit end
corrections cancel.  This is the comparison used for a relative index
or area calculation; no individual end correction is assumed zero. -/
theorem signedSquareClass_transverse_reparam_sub
    (L : O → Set Y) (a b : O) (F G : C(Square, Y))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b)
    (hOutput : ∀ t, F (0, t) = G (0, t))
    (hInput : ∀ t, F (1, t) = G (1, t))
    (r : C(ChordInterval, ChordInterval)) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (H : C(Square, ChordInterval))
    (hStart : ∀ t, H (0, t) = t) (hFinish : ∀ t, H (1, t) = r t)
    (hLower : ∀ τ, H (τ, 0) = 0) (hUpper : ∀ τ, H (τ, 1) = 1) :
    signedSquareClass L a b (F.comp (squareTransverseReparam r))
        (fun s ↦ by simpa only [ContinuousMap.comp_apply, squareTransverseReparam,
          ContinuousMap.coe_mk, hr₀] using hF₀ s)
        (fun s ↦ by simpa only [ContinuousMap.comp_apply, squareTransverseReparam,
          ContinuousMap.coe_mk, hr₁] using hF₁ s) -
      signedSquareClass L a b (G.comp (squareTransverseReparam r))
        (fun s ↦ by simpa only [ContinuousMap.comp_apply, squareTransverseReparam,
          ContinuousMap.coe_mk, hr₀] using hG₀ s)
        (fun s ↦ by simpa only [ContinuousMap.comp_apply, squareTransverseReparam,
          ContinuousMap.coe_mk, hr₁] using hG₁ s) =
      signedSquareClass L a b F hF₀ hF₁ - signedSquareClass L a b G hG₀ hG₁ := by
  rw [signedSquareClass_transverse_reparam_correction L a b F hF₀ hF₁ r hr₀ hr₁
    H hStart hFinish hLower hUpper,
    signedSquareClass_transverse_reparam_correction L a b G hG₀ hG₁ r hr₀ hr₁
    H hStart hFinish hLower hUpper]
  have ho : F.comp (squareEndParameterHomotopy H 0) =
      G.comp (squareEndParameterHomotopy H 0) := by
    ext q
    exact hOutput (H q)
  have hi : F.comp (squareEndParameterHomotopy H 1) =
      G.comp (squareEndParameterHomotopy H 1) := by
    ext q
    exact hInput (H q)
  have hg₀ (e τ : ChordInterval) :
      (G.comp (squareEndParameterHomotopy H e)) (τ, 0) ∈ L a := by
    simpa only [ContinuousMap.comp_apply, squareEndParameterHomotopy,
      ContinuousMap.coe_mk, hLower] using hG₀ e
  have hg₁ (e τ : ChordInterval) :
      (G.comp (squareEndParameterHomotopy H e)) (τ, 1) ∈ L b := by
    simpa only [ContinuousMap.comp_apply, squareEndParameterHomotopy,
      ContinuousMap.coe_mk, hUpper] using hG₁ e
  rw [signedClass_congr L a b ho _ _ (hg₀ 0) (hg₁ 0),
    signedClass_congr L a b hi _ _ (hg₀ 1) (hg₁ 1)]
  abel

end JainFirst.Unconditional.ContinuationCollaredClass
