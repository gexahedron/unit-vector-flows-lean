module

public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.SignedSquareReflection
public import JainFirst.Pairwise.NativeContinuationEndpointActualChain
import all JainFirst.Floer.SignedSquareClass
import all JainFirst.Native.BlockG2ClassSubdivision

/-!
# Moving the internal cuts of a capped square

The seams between an endpoint cap and its middle window may move during a
homotopy. They are glued pointwise before applying fixed-full-path invariance.
Only the two exterior paths are held fixed. The positive cap is traversed
backwards, so its contribution has the original minus sign.

The construction below is continuous in all three pieces and does not assume
a class identity or a homotopy of the already glued maps.
-/

@[expose] public noncomputable section

open CategoryTheory Manifold Set
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer Native.BlockG2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => ChordInterval × ChordInterval

section Pasting

variable {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]

/-- Restrict one jointly continuous family to its original parameter. -/
def squareSlice (F : C(P × Square, Y)) (p : P) : C(Square, Y) :=
  F.comp ((ContinuousMap.const Square p).prodMk (ContinuousMap.id _))

/-- The two clamped affine coordinates used to paste at the midpoint. -/
def joinCoordinate (right : Bool) (s : ChordInterval) : ChordInterval :=
  projIcc 0 1 zero_le_one (2 * (s : ℝ) - if right then 1 else 0)

theorem continuous_joinCoordinate (right : Bool) : Continuous (joinCoordinate right) := by
  exact continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)

@[simp] theorem joinCoordinate_left_zero : joinCoordinate false 0 = 0 := by
  simp [joinCoordinate]

@[simp] theorem joinCoordinate_right_one : joinCoordinate true 1 = 1 := by
  norm_num [joinCoordinate]

theorem joinCoordinate_left_half {s : ChordInterval} (hs : (s : ℝ) = 1 / 2) :
    joinCoordinate false s = 1 := by
  norm_num [joinCoordinate, hs]

theorem joinCoordinate_right_half {s : ChordInterval} (hs : (s : ℝ) = 1 / 2) :
    joinCoordinate true s = 0 := by
  norm_num [joinCoordinate, hs]

/-- Join two families along the same complete, possibly moving, seam. -/
def joinSquareFamily (F G : C(P × Square, Y))
    (hseam : ∀ p t, F (p, (1, t)) = G (p, (0, t))) : C(P × Square, Y) where
  toFun q := if (q.2.1 : ℝ) ≤ 1 / 2 then
    F (q.1, (joinCoordinate false q.2.1, q.2.2)) else
    G (q.1, (joinCoordinate true q.2.1, q.2.2))
  continuous_toFun := by
    have hf : Continuous (fun q : P × Square ↦
        F (q.1, (joinCoordinate false q.2.1, q.2.2))) :=
      F.continuous.comp (continuous_fst.prodMk
        (((continuous_joinCoordinate false).comp continuous_snd.fst).prodMk
          continuous_snd.snd))
    have hg : Continuous (fun q : P × Square ↦
        G (q.1, (joinCoordinate true q.2.1, q.2.2))) :=
      G.continuous.comp (continuous_fst.prodMk
        (((continuous_joinCoordinate true).comp continuous_snd.fst).prodMk
          continuous_snd.snd))
    refine Continuous.if_le hf hg
      (continuous_subtype_val.comp continuous_snd.fst) continuous_const ?_
    intro q hq
    rw [joinCoordinate_left_half hq, joinCoordinate_right_half hq]
    exact hseam q.1 q.2.2

theorem joinSquareFamily_left (F G : C(P × Square, Y))
    (hseam : ∀ p t, F (p, (1, t)) = G (p, (0, t))) (p : P) (t : ChordInterval) :
    joinSquareFamily F G hseam (p, (0, t)) = F (p, (0, t)) := by
  norm_num [joinSquareFamily]

theorem joinSquareFamily_right (F G : C(P × Square, Y))
    (hseam : ∀ p t, F (p, (1, t)) = G (p, (0, t))) (p : P) (t : ChordInterval) :
    joinSquareFamily F G hseam (p, (1, t)) = G (p, (1, t)) := by
  norm_num [joinSquareFamily]

theorem joinSquareFamily_side (F G : C(P × Square, Y))
    (hseam : ∀ p t, F (p, (1, t)) = G (p, (0, t)))
    (S : Set Y) (t : ChordInterval)
    (hF : ∀ p s, F (p, (s, t)) ∈ S) (hG : ∀ p s, G (p, (s, t)) ∈ S)
    (p : P) (s : ChordInterval) : joinSquareFamily F G hseam (p, (s, t)) ∈ S := by
  change (if (s : ℝ) ≤ 1 / 2 then _ else _) ∈ S
  split_ifs
  · exact hF p _
  · exact hG p _

theorem joinSquareFamily_first_half (F G : C(P × Square, Y))
    (hseam : ∀ p t, F (p, (1, t)) = G (p, (0, t))) (p : P) :
    (squareSlice (joinSquareFamily F G hseam) p).comp (halfSquare false) =
      squareSlice F p := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  have hs : (halfInterval false s : ℝ) ≤ 1 / 2 := by
    change (s : ℝ) / 2 ≤ 1 / 2
    linarith [s.property.2]
  have hcoord : joinCoordinate false (halfInterval false s) = s := by
    change projIcc 0 1 zero_le_one (2 * ((s : ℝ) / 2) - 0) = s
    have h : 2 * ((s : ℝ) / 2) - 0 = (s : ℝ) := by ring
    rw [h, projIcc_of_mem zero_le_one s.property]
  change (if (halfInterval false s : ℝ) ≤ 1 / 2 then
    F (p,(joinCoordinate false (halfInterval false s),t)) else
    G (p,(joinCoordinate true (halfInterval false s),t))) = F (p,(s,t))
  rw [ite_eq_left hs, hcoord]

theorem joinSquareFamily_second_half (F G : C(P × Square, Y))
    (hseam : ∀ p t, F (p, (1, t)) = G (p, (0, t))) (p : P) :
    (squareSlice (joinSquareFamily F G hseam) p).comp (halfSquare true) =
      squareSlice G p := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  have hcoord : joinCoordinate true (halfInterval true s) = s := by
    change projIcc 0 1 zero_le_one (2 * (((s : ℝ) + 1) / 2) - 1) = s
    have h : 2 * (((s : ℝ) + 1) / 2) - 1 = (s : ℝ) := by ring
    rw [h, projIcc_of_mem zero_le_one s.property]
  change (if (halfInterval true s : ℝ) ≤ 1 / 2 then
    F (p,(joinCoordinate false (halfInterval true s),t)) else
    G (p,(joinCoordinate true (halfInterval true s),t))) = G (p,(s,t))
  by_cases hs : (halfInterval true s : ℝ) ≤ 1 / 2
  · have hs0 : s = 0 := by
      apply Subtype.ext
      change (s : ℝ) = 0
      change ((s : ℝ) + 1) / 2 ≤ 1 / 2 at hs
      linarith [s.property.1]
    subst s
    rw [ite_eq_left hs, joinCoordinate_left_half (by norm_num [halfInterval])]
    exact hseam p t
  · rw [ite_eq_right hs, hcoord]

theorem signedClass_congr {O : Type} (L : O → Set Y) (a b : O)
    {F G : C(Square,Y)} (h : F = G)
    (hF₀ : ∀ s, F (s,0) ∈ L a) (hF₁ : ∀ s, F (s,1) ∈ L b)
    (hG₀ : ∀ s, G (s,0) ∈ L a) (hG₁ : ∀ s, G (s,1) ∈ L b) :
    signedSquareClass L a b F hF₀ hF₁ = signedSquareClass L a b G hG₀ hG₁ := by
  subst G
  rfl

/-- The actual moving-seam paste adds the two signed classes. -/
theorem joinSquareFamily_class {O : Type} (L : O → Set Y) (a b : O)
    (F G : C(P × Square,Y))
    (hseam : ∀ p t, F (p,(1,t)) = G (p,(0,t)))
    (hF₀ : ∀ p s, F (p,(s,0)) ∈ L a) (hF₁ : ∀ p s, F (p,(s,1)) ∈ L b)
    (hG₀ : ∀ p s, G (p,(s,0)) ∈ L a) (hG₁ : ∀ p s, G (p,(s,1)) ∈ L b)
    (p : P) :
    signedSquareClass L a b (squareSlice (joinSquareFamily F G hseam) p)
        (joinSquareFamily_side F G hseam (L a) 0 hF₀ hG₀ p)
        (joinSquareFamily_side F G hseam (L b) 1 hF₁ hG₁ p) =
      signedSquareClass L a b (squareSlice F p) (hF₀ p) (hF₁ p) +
        signedSquareClass L a b (squareSlice G p) (hG₀ p) (hG₁ p) := by
  rw [signedSquareClass_subdivision]
  exact congrArg₂ (· + ·)
    (signedClass_congr L a b (joinSquareFamily_first_half F G hseam p) _ _ _ _)
    (signedClass_congr L a b (joinSquareFamily_second_half F G hseam p) _ _ _ _)

/-- Reverse only the longitudinal parameter, retaining the entire transverse path. -/
def reverseSquareFamily (F : C(P × Square,Y)) : C(P × Square,Y) :=
  ⟨fun q ↦ F (q.1,(unitInterval.symm q.2.1,q.2.2)),
    F.continuous.comp (continuous_fst.prodMk
      ((unitInterval.continuous_symm.comp continuous_snd.fst).prodMk continuous_snd.snd))⟩

theorem reverseSquareFamily_class {O : Type} (L : O → Set Y) (a b : O)
    (F : C(P × Square,Y))
    (hF₀ : ∀ p s, F (p,(s,0)) ∈ L a) (hF₁ : ∀ p s, F (p,(s,1)) ∈ L b) (p : P) :
    signedSquareClass L a b (squareSlice (reverseSquareFamily F) p)
        (fun s ↦ hF₀ p (unitInterval.symm s))
        (fun s ↦ hF₁ p (unitInterval.symm s)) =
      -signedSquareClass L a b (squareSlice F p) (hF₀ p) (hF₁ p) := by
  exact signedSquareClass_length_reverse L a b (squareSlice F p) (hF₀ p) (hF₁ p)
    ⟨unitInterval.symm,unitInterval.continuous_symm⟩ (by simp) (by simp)

end Pasting

section Homotopy

variable {Y O : Type} [TopologicalSpace Y]

/-- A jointly continuous three-piece deformation preserves its original
signed cap-window class when the full exterior paths are fixed. The seams
may move; their pointwise agreement is retained throughout. -/
theorem capped_class_eq_of_continuous_pieces
    (L : O → Set Y) (a b : O)
    (negative window positive : C(ChordInterval × Square,Y))
    (hleft : ∀ τ t, negative (τ,(1,t)) = window (τ,(0,t)))
    (hright : ∀ τ t, positive (τ,(1,t)) = window (τ,(1,t)))
    (hn₀ : ∀ τ s, negative (τ,(s,0)) ∈ L a)
    (hn₁ : ∀ τ s, negative (τ,(s,1)) ∈ L b)
    (hw₀ : ∀ τ s, window (τ,(s,0)) ∈ L a)
    (hw₁ : ∀ τ s, window (τ,(s,1)) ∈ L b)
    (hp₀ : ∀ τ s, positive (τ,(s,0)) ∈ L a)
    (hp₁ : ∀ τ s, positive (τ,(s,1)) ∈ L b)
    (output input : C(ChordInterval,Y))
    (houtput : ∀ τ t, negative (τ,(0,t)) = output t)
    (hinput : ∀ τ t, positive (τ,(0,t)) = input t) :
    (signedSquareClass L a b (squareSlice negative 0) (hn₀ 0) (hn₁ 0) +
        signedSquareClass L a b (squareSlice window 0) (hw₀ 0) (hw₁ 0) -
        signedSquareClass L a b (squareSlice positive 0) (hp₀ 0) (hp₁ 0)) =
      (signedSquareClass L a b (squareSlice negative 1) (hn₀ 1) (hn₁ 1) +
        signedSquareClass L a b (squareSlice window 1) (hw₀ 1) (hw₁ 1) -
        signedSquareClass L a b (squareSlice positive 1) (hp₀ 1) (hp₁ 1)) := by
  let first := joinSquareFamily negative window hleft
  have hf₀ := joinSquareFamily_side negative window hleft (L a) 0 hn₀ hw₀
  have hf₁ := joinSquareFamily_side negative window hleft (L b) 1 hn₁ hw₁
  let reversed := reverseSquareFamily positive
  have hr₀ : ∀ τ s, reversed (τ,(s,0)) ∈ L a := fun τ s ↦ hp₀ τ (unitInterval.symm s)
  have hr₁ : ∀ τ s, reversed (τ,(s,1)) ∈ L b := fun τ s ↦ hp₁ τ (unitInterval.symm s)
  have hseam : ∀ τ t, first (τ,(1,t)) = reversed (τ,(0,t)) := by
    intro τ t
    rw [joinSquareFamily_right]
    change window (τ,(1,t)) = positive (τ,(unitInterval.symm 0,t))
    simpa using (hright τ t).symm
  let joined := joinSquareFamily first reversed hseam
  have hj₀ := joinSquareFamily_side first reversed hseam (L a) 0 hf₀ hr₀
  have hj₁ := joinSquareFamily_side first reversed hseam (L b) 1 hf₁ hr₁
  have hformula (τ : ChordInterval) :
      signedSquareClass L a b (squareSlice joined τ) (hj₀ τ) (hj₁ τ) =
        signedSquareClass L a b (squareSlice negative τ) (hn₀ τ) (hn₁ τ) +
          signedSquareClass L a b (squareSlice window τ) (hw₀ τ) (hw₁ τ) -
          signedSquareClass L a b (squareSlice positive τ) (hp₀ τ) (hp₁ τ) := by
    rw [joinSquareFamily_class L a b first reversed hseam hf₀ hf₁ hr₀ hr₁,
      joinSquareFamily_class L a b negative window hleft hn₀ hn₁ hw₀ hw₁,
      reverseSquareFamily_class L a b positive hp₀ hp₁]
    simp only [sub_eq_add_neg]
  let H : (squareSlice joined 0).Homotopy (squareSlice joined 1) :=
    { toFun := joined
      continuous_toFun := joined.continuous
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  have heq := signedSquareClass_eq_of_fixed_end_homotopy L a b
    (squareSlice joined 0) (squareSlice joined 1) (hj₀ 0) (hj₁ 0) (hj₀ 1) (hj₁ 1)
    H output input hj₀ hj₁
    (fun τ t ↦ by
      change joined (τ,(0,t)) = _
      rw [joinSquareFamily_left,joinSquareFamily_left]
      exact houtput τ t)
    (fun τ t ↦ by
      change joined (τ,(1,t)) = _
      rw [joinSquareFamily_right]
      change positive (τ,(unitInterval.symm 1,t)) = _
      simpa using hinput τ t)
  exact (hformula 0).symm.trans (heq.trans (hformula 1))

end Homotopy

section SmoothEndpoints

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {L : Bool → Set M}

open Pairwise.NativeContinuationEndpointChain

/-- Read the comparison back on two prescribed smooth capped windows.
Only their actual three map equalities are required; neither endpoint
class equality nor a comparison homotopy is a hypothesis. -/
theorem SmoothCappedWindow.class_eq_of_continuous_pieces
    (C₀ C₁ : SmoothCappedWindow IM L)
    (negative window positive : C(ChordInterval × Square,M))
    (hleft : ∀ τ t, negative (τ,(1,t)) = window (τ,(0,t)))
    (hright : ∀ τ t, positive (τ,(1,t)) = window (τ,(1,t)))
    (hn₀ : ∀ τ s, negative (τ,(s,0)) ∈ L false)
    (hn₁ : ∀ τ s, negative (τ,(s,1)) ∈ L true)
    (hw₀ : ∀ τ s, window (τ,(s,0)) ∈ L false)
    (hw₁ : ∀ τ s, window (τ,(s,1)) ∈ L true)
    (hp₀ : ∀ τ s, positive (τ,(s,0)) ∈ L false)
    (hp₁ : ∀ τ s, positive (τ,(s,1)) ∈ L true)
    (output input : C(ChordInterval,M))
    (houtput : ∀ τ t, negative (τ,(0,t)) = output t)
    (hinput : ∀ τ t, positive (τ,(0,t)) = input t)
    (hnStart : squareSlice negative 0 = C₀.negativeSquare)
    (hwStart : squareSlice window 0 = C₀.windowSquare)
    (hpStart : squareSlice positive 0 = C₀.positiveSquare)
    (hnFinish : squareSlice negative 1 = C₁.negativeSquare)
    (hwFinish : squareSlice window 1 = C₁.windowSquare)
    (hpFinish : squareSlice positive 1 = C₁.positiveSquare) :
    C₀.polygonClass = C₁.polygonClass := by
  have hcompare := capped_class_eq_of_continuous_pieces L false true
    negative window positive hleft hright hn₀ hn₁ hw₀ hw₁ hp₀ hp₁
    output input houtput hinput
  have hread (τ : ChordInterval) (C : SmoothCappedWindow IM L)
      (hn : squareSlice negative τ = C.negativeSquare)
      (hw : squareSlice window τ = C.windowSquare)
      (hp : squareSlice positive τ = C.positiveSquare) :
      signedSquareClass L false true (squareSlice negative τ) (hn₀ τ) (hn₁ τ) +
          signedSquareClass L false true (squareSlice window τ) (hw₀ τ) (hw₁ τ) -
          signedSquareClass L false true (squareSlice positive τ) (hp₀ τ) (hp₁ τ) =
        C.polygonClass := by
    exact congrArg₂ (· - ·)
      (congrArg₂ (· + ·)
        (signedClass_congr L false true hn _ _ _ _)
        (signedClass_congr L false true hw _ _ _ _))
      (signedClass_congr L false true hp _ _ _ _)
  exact (hread 0 C₀ hnStart hwStart hpStart).symm.trans
    (hcompare.trans (hread 1 C₁ hnFinish hwFinish hpFinish))

end SmoothEndpoints

end JainFirst.Unconditional.ContinuationCollaredClass
