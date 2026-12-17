module

public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.Cards.ClassInvariant2Cone
public import TauCeti.Topology.UnitInterval.Contractible
import all JainFirst.Floer.SignedSquareClassCore

/-!
# Exact end corrections for a continuous labelled-square homotopy

The full exterior paths may move. Comparing the four vertical faces in
the contractible source cube retains their two signed correction squares.
Only after identifying those complete end families may they be cancelled.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set Topology
open scoped Topology unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1800000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
local notation "Cube" => CI × Square

private def cubeHorizontalSide (b : Bool) : Set Cube :=
  {q | q.2.2 = if b then 1 else 0}

private def cubeHorizontalSideEquiv (b : Bool) :
    cubeHorizontalSide b ≃ₜ Square where
  toFun q := (q.val.1, q.val.2.1)
  invFun q := ⟨(q.1, q.2, if b then 1 else 0), rfl⟩
  left_inv q := Subtype.ext (Prod.ext rfl (Prod.ext rfl q.property.symm))
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.fst
  continuous_invFun := (continuous_fst.prodMk
    (continuous_snd.prodMk continuous_const)).subtype_mk _

private instance (b : Bool) : ContractibleSpace (cubeHorizontalSide b) :=
  (cubeHorizontalSideEquiv b).contractibleSpace

private def cubeSlice (τ : CI) : C(Square, Cube) :=
  ⟨fun q ↦ (τ, q), continuous_const.prodMk continuous_id⟩

private def cubeEnd (s : CI) : C(Square, Cube) :=
  ⟨fun q ↦ (q.1, s, q.2),
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩

private theorem cubeSlice_lower (τ s : CI) :
    cubeSlice τ (s, 0) ∈ cubeHorizontalSide false := rfl

private theorem cubeSlice_upper (τ s : CI) :
    cubeSlice τ (s, 1) ∈ cubeHorizontalSide true := rfl

private theorem cubeEnd_lower (s τ : CI) :
    cubeEnd s (τ, 0) ∈ cubeHorizontalSide false := rfl

private theorem cubeEnd_upper (s τ : CI) :
    cubeEnd s (τ, 1) ∈ cubeHorizontalSide true := rfl

private theorem cube_source_end_correction :
    signedSquareClass cubeHorizontalSide false true (cubeSlice 1)
        (cubeSlice_lower 1) (cubeSlice_upper 1) =
      signedSquareClass cubeHorizontalSide false true (cubeSlice 0)
          (cubeSlice_lower 0) (cubeSlice_upper 0) +
        signedSquareClass cubeHorizontalSide false true (cubeEnd 1)
          (cubeEnd_lower 1) (cubeEnd_upper 1) -
        signedSquareClass cubeHorizontalSide false true (cubeEnd 0)
          (cubeEnd_lower 0) (cubeEnd_upper 0) := by
  apply polygonClass_boundary_injective_of_contractibleSpace
  simp only [map_add, map_sub, signedSquareClass_boundary, signedSquareEnd,
    signedSquareSide, cubeSlice, cubeEnd, ContinuousMap.coe_mk]
  simp only [sub_eq_add_neg,neg_add_rev,neg_neg]
  abel

variable {Y O : Type} [TopologicalSpace Y]

/-- The literal two-parameter family of one full exterior chord path. -/
def squareHomotopyEnd (H : C(Cube, Y)) (s : CI) : C(Square, Y) :=
  H.comp ⟨fun q ↦ (q.1,s,q.2),
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)⟩

/-- Exact integral comparison under a homotopy preserving the two labels.
The two complete exterior paths are allowed to move and are retained as
right-minus-left correction squares. -/
theorem signedSquareClass_homotopy_end_correction
    (L : O → Set Y) (a b : O) (u v : C(Square, Y))
    (hu₀ : ∀ s, u (s, 0) ∈ L a) (hu₁ : ∀ s, u (s, 1) ∈ L b)
    (hv₀ : ∀ s, v (s, 0) ∈ L a) (hv₁ : ∀ s, v (s, 1) ∈ L b)
    (H : u.Homotopy v)
    (hLower : ∀ τ s, H (τ, (s, 0)) ∈ L a)
    (hUpper : ∀ τ s, H (τ, (s, 1)) ∈ L b) :
    signedSquareClass L a b v hv₀ hv₁ =
      signedSquareClass L a b u hu₀ hu₁ +
        signedSquareClass L a b (squareHomotopyEnd H.toContinuousMap 1)
          (fun τ ↦ hLower τ 1) (fun τ ↦ hUpper τ 1) -
        signedSquareClass L a b (squareHomotopyEnd H.toContinuousMap 0)
          (fun τ ↦ hLower τ 0) (fun τ ↦ hUpper τ 0) := by
  let labels : Bool → O := Bool.rec a b
  have hSide (i : Bool) :
      MapsTo (TopCat.ofHom H.toContinuousMap) (cubeHorizontalSide i) (L (labels i)) := by
    rintro ⟨τ, s, t⟩ ht
    cases i
    · change t = 0 at ht
      subst t
      exact hLower τ s
    · change t = 1 at ht
      subst t
      exact hUpper τ s
  have h := congrArg
    (fun c : PolygonClass (TopCat.of Cube) cubeHorizontalSide ↦
      PolygonClass.map cubeHorizontalSide L (TopCat.ofHom H.toContinuousMap) labels hSide c)
    cube_source_end_correction
  rw [map_sub, map_add, signedSquareClass_map, signedSquareClass_map,
    signedSquareClass_map, signedSquareClass_map] at h
  have h₀ : H.toContinuousMap.comp (cubeSlice 0) = u := by
    ext q
    exact H.apply_zero q
  have h₁ : H.toContinuousMap.comp (cubeSlice 1) = v := by
    ext q
    exact H.apply_one q
  have hMap : (TopCat.ofHom H.toContinuousMap).hom = H.toContinuousMap := rfl
  simpa only [hMap,labels,h₀,h₁,squareHomotopyEnd,cubeEnd] using h

private theorem signedClass_congr
    (L : O → Set Y) (a b : O) {F G : C(Square, Y)} (h : F = G)
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b) :
    signedSquareClass L a b F hF₀ hF₁ = signedSquareClass L a b G hG₀ hG₁ := by
  subst G
  rfl

/-- Two homotopies with the same complete exterior path families have
equal class differences. No individual end correction is discarded. -/
theorem signedSquareClass_homotopy_sub_of_end_readbacks
    (L : O → Set Y) (a b : O) (u v u' v' : C(Square, Y))
    (hu₀ : ∀ s, u (s, 0) ∈ L a) (hu₁ : ∀ s, u (s, 1) ∈ L b)
    (hv₀ : ∀ s, v (s, 0) ∈ L a) (hv₁ : ∀ s, v (s, 1) ∈ L b)
    (hu'₀ : ∀ s, u' (s, 0) ∈ L a) (hu'₁ : ∀ s, u' (s, 1) ∈ L b)
    (hv'₀ : ∀ s, v' (s, 0) ∈ L a) (hv'₁ : ∀ s, v' (s, 1) ∈ L b)
    (H : u.Homotopy v) (H' : u'.Homotopy v')
    (hLower : ∀ τ s, H (τ, (s, 0)) ∈ L a)
    (hUpper : ∀ τ s, H (τ, (s, 1)) ∈ L b)
    (hLower' : ∀ τ s, H' (τ, (s, 0)) ∈ L a)
    (hUpper' : ∀ τ s, H' (τ, (s, 1)) ∈ L b)
    (hOutput : ∀ τ t, H (τ, (0, t)) = H' (τ, (0, t)))
    (hInput : ∀ τ t, H (τ, (1, t)) = H' (τ, (1, t))) :
    signedSquareClass L a b v hv₀ hv₁ - signedSquareClass L a b v' hv'₀ hv'₁ =
      signedSquareClass L a b u hu₀ hu₁ - signedSquareClass L a b u' hu'₀ hu'₁ := by
  rw [signedSquareClass_homotopy_end_correction L a b u v hu₀ hu₁ hv₀ hv₁
      H hLower hUpper,
    signedSquareClass_homotopy_end_correction L a b u' v' hu'₀ hu'₁ hv'₀ hv'₁
      H' hLower' hUpper']
  have ho : squareHomotopyEnd H.toContinuousMap 0 =
      squareHomotopyEnd H'.toContinuousMap 0 :=
    ContinuousMap.ext fun q ↦ hOutput q.1 q.2
  have hi : squareHomotopyEnd H.toContinuousMap 1 =
      squareHomotopyEnd H'.toContinuousMap 1 :=
    ContinuousMap.ext fun q ↦ hInput q.1 q.2
  rw [signedClass_congr L a b ho
      (fun τ ↦ hLower τ 0) (fun τ ↦ hUpper τ 0)
      (fun τ ↦ hLower' τ 0) (fun τ ↦ hUpper' τ 0),
    signedClass_congr L a b hi
      (fun τ ↦ hLower τ 1) (fun τ ↦ hUpper τ 1)
      (fun τ ↦ hLower' τ 1) (fun τ ↦ hUpper' τ 1)]
  abel

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.signedSquareClass_homotopy_end_correction
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signedSquareClass_homotopy_sub_of_end_readbacks
