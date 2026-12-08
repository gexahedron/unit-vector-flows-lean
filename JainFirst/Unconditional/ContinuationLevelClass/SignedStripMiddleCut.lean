module

public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.SignedSquareReparametrization
public import Mathlib.Topology.Subpath

/-!
# A common-cut difference on the original labelled compact strip

The same finite longitudinal middle is inserted between literal
left and right pieces, using a genuine path in the original signed
square coordinate. When the two original maps agree off those cuts,
both complete exterior pieces cancel in their integral difference.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI

variable {M O : Type} [TopologicalSpace M]

/-- Prefix/suffix path in the original compactification, linear in its
literal longitudinal reading. The middle path may use a different
actual ordered physical clock. -/
def signedStripCoordinateSegment (a b : CI) : Path a b :=
  ⟨⟨Icc.convexComb a b,Icc.continuous_convexComb _ _⟩,Icc.convexComb_zero _ _,Icc.convexComb_one _ _⟩

private theorem class_congr (L : O → Set M) (lo hi : O)
    {f g : C(Sq,M)} (h : f = g)
    (hf₀ : ∀ t, f (t,0) ∈ L lo) (hf₁ : ∀ t, f (t,1) ∈ L hi)
    (hg₀ : ∀ t, g (t,0) ∈ L lo) (hg₁ : ∀ t, g (t,1) ∈ L hi) :
    signedSquareClass L lo hi f hf₀ hf₁ = signedSquareClass L lo hi g hg₀ hg₁ := by
  subst g
  rfl

private theorem mappedPathClass_read (L : O → Set M) (lo hi : O)
    (f : C(Sq,M)) (hf₀ : ∀ t, f (t,0) ∈ L lo) (hf₁ : ∀ t, f (t,1) ∈ L hi)
    {a b : CI} (r : Path a b) :
    signedSquareClass L lo hi (r.map f.curry.continuous).toContinuousMap.uncurry
      (fun t ↦ hf₀ (r t)) (fun t ↦ hf₁ (r t)) =
    signedSquareClass L lo hi (f.comp (squareLengthReparam r.toContinuousMap))
      (fun t ↦ hf₀ (r t)) (fun t ↦ hf₁ (r t)) := by
  exact class_congr L lo hi (ContinuousMap.ext fun _ ↦ rfl) _ _ _ _

/-- The actual path middle and both actual exterior pieces give the
whole original signed-square class. Both full ends are retained. -/
theorem signedSquareClass_eq_three_coordinate_pieces
    (L : O → Set M) (lo hi : O) (f : C(Sq,M))
    (hf₀ : ∀ t, f (t,0) ∈ L lo) (hf₁ : ∀ t, f (t,1) ∈ L hi)
    {a b : CI} (m : Path a b) :
    let l := signedStripCoordinateSegment 0 a
    let r := signedStripCoordinateSegment b 1
    signedSquareClass L lo hi f hf₀ hf₁ =
      signedSquareClass L lo hi (f.comp (squareLengthReparam l.toContinuousMap))
        (fun t ↦ hf₀ (l t)) (fun t ↦ hf₁ (l t)) +
      (signedSquareClass L lo hi (f.comp (squareLengthReparam m.toContinuousMap))
        (fun t ↦ hf₀ (m t)) (fun t ↦ hf₁ (m t)) +
      signedSquareClass L lo hi (f.comp (squareLengthReparam r.toContinuousMap))
        (fun t ↦ hf₀ (r t)) (fun t ↦ hf₁ (r t))) := by
  let l := signedStripCoordinateSegment 0 a
  let r := signedStripCoordinateSegment b 1
  let F := f.curry
  obtain ⟨hmr₀,hmr₁,hmr⟩ := signedSquareClass_path_trans L lo hi
    (m.map F.continuous) (r.map F.continuous)
    (fun t ↦ hf₀ (m t)) (fun t ↦ hf₁ (m t)) (fun t ↦ hf₀ (r t)) (fun t ↦ hf₁ (r t))
  obtain ⟨hAll₀,hAll₁,hAll⟩ := signedSquareClass_path_trans L lo hi
    (l.map F.continuous) ((m.map F.continuous).trans (r.map F.continuous))
    (fun t ↦ hf₀ (l t)) (fun t ↦ hf₁ (l t)) hmr₀ hmr₁
  rw [hmr] at hAll
  rw [mappedPathClass_read L lo hi f hf₀ hf₁ l,
    mappedPathClass_read L lo hi f hf₀ hf₁ m,
    mappedPathClass_read L lo hi f hf₀ hf₁ r] at hAll
  let aAll := (l.trans (m.trans r)).toContinuousMap
  have hRead : ((l.map F.continuous).trans ((m.map F.continuous).trans
      (r.map F.continuous))).toContinuousMap.uncurry = f.comp (squareLengthReparam aAll) := by
    rw [← Path.map_trans,← Path.map_trans]
    rfl
  have he := class_congr L lo hi hRead hAll₀ hAll₁
    (fun t ↦ hf₀ (aAll t)) (fun t ↦ hf₁ (aAll t))
  have hRep := signedSquareClass_length_reparam L lo hi f hf₀ hf₁ aAll
    (l.trans (m.trans r)).source (l.trans (m.trans r)).target
  exact hRep.symm.trans (he.symm.trans hAll)

/-- Equality on both entire compactified exterior pieces cancels the
actual end pieces, not just their chord endpoints. -/
theorem signedSquareClass_diff_eq_middle_coordinate_piece
    (L : O → Set M) (lo hi : O) (f g : C(Sq,M))
    (hf₀ : ∀ t, f (t,0) ∈ L lo) (hf₁ : ∀ t, f (t,1) ∈ L hi)
    (hg₀ : ∀ t, g (t,0) ∈ L lo) (hg₁ : ∀ t, g (t,1) ∈ L hi)
    {a b : CI} (m : Path a b)
    (hAgree : ∀ s t : CI, s ≤ a ∨ b ≤ s → f (s,t) = g (s,t)) :
    signedSquareClass L lo hi f hf₀ hf₁ - signedSquareClass L lo hi g hg₀ hg₁ =
      signedSquareClass L lo hi (f.comp (squareLengthReparam m.toContinuousMap))
        (fun t ↦ hf₀ (m t)) (fun t ↦ hf₁ (m t)) -
      signedSquareClass L lo hi (g.comp (squareLengthReparam m.toContinuousMap))
        (fun t ↦ hg₀ (m t)) (fun t ↦ hg₁ (m t)) := by
  let l := signedStripCoordinateSegment 0 a
  let r := signedStripCoordinateSegment b 1
  have hL : f.comp (squareLengthReparam l.toContinuousMap) =
      g.comp (squareLengthReparam l.toContinuousMap) := by
    apply ContinuousMap.ext
    rintro ⟨s,t⟩
    exact hAgree (l s) t (Or.inl (Icc.convexComb_le (show (0:CI) ≤ a from a.property.1) s))
  have hR : f.comp (squareLengthReparam r.toContinuousMap) =
      g.comp (squareLengthReparam r.toContinuousMap) := by
    apply ContinuousMap.ext
    rintro ⟨s,t⟩
    exact hAgree (r s) t (Or.inr (Icc.le_convexComb (show b ≤ (1:CI) from b.property.2) s))
  have hCL := class_congr L lo hi hL (fun t ↦ hf₀ (l t)) (fun t ↦ hf₁ (l t))
    (fun t ↦ hg₀ (l t)) (fun t ↦ hg₁ (l t))
  have hCR := class_congr L lo hi hR (fun t ↦ hf₀ (r t)) (fun t ↦ hf₁ (r t))
    (fun t ↦ hg₀ (r t)) (fun t ↦ hg₁ (r t))
  have hf := signedSquareClass_eq_three_coordinate_pieces L lo hi f hf₀ hf₁ m
  have hg := signedSquareClass_eq_three_coordinate_pieces L lo hi g hg₀ hg₁ m
  simp only [show signedStripCoordinateSegment 0 a = l from rfl,
    show signedStripCoordinateSegment b 1 = r from rfl] at hf hg
  rw [hf,hg,hCL,hCR]
  abel

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signedSquareClass_diff_eq_middle_coordinate_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signedSquareClass_diff_eq_middle_coordinate_piece
