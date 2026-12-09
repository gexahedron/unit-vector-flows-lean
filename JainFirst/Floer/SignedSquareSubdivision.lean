module

public import JainFirst.Floer.SignedSquareClass
public import JainFirst.Native.BlockG2ClassSubdivision
import all JainFirst.Floer.SignedSquareClass
import all JainFirst.Native.BlockG2SquareMapClass
import all JainFirst.Native.BlockG2ClassSubdivision
import all JainFirst.StripRelativeClassSquare
import all JainFirst.RelativeEvaluation

/-! The integral subdivision identity for an actual continuous square with
its two original labels, allowing both sides to have the same label. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set
open scoped unitInterval

namespace JainFirst.Floer

open Native.BlockG2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => ChordInterval × ChordInterval

variable {Y O : Type} [TopologicalSpace Y]

/-- Each actual half-square carries the same lower trace label. -/
theorem signedSquareHalf_lower (L : O → Set Y) (a : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (b : Bool) (s : ChordInterval) :
    (F.comp (halfSquare b)) (s, 0) ∈ L a :=
  hLower (halfInterval b s)

/-- Each actual half-square carries the same upper trace label. -/
theorem signedSquareHalf_upper (L : O → Set Y) (a : O) (F : C(Square, Y))
    (hUpper : ∀ s, F (s, 1) ∈ L a) (b : Bool) (s : ChordInterval) :
    (F.comp (halfSquare b)) (s, 1) ∈ L a :=
  hUpper (halfInterval b s)

/-- The exterior paths are unchanged and the seam is one literal common
forward path, including when that path is nonconstant. -/
theorem signedSquareEnd_halfSquares (F : C(Square, Y)) :
    signedSquareEnd (F.comp (halfSquare false)) 0 = signedSquareEnd F 0 ∧
      signedSquareEnd (F.comp (halfSquare false)) 1 =
        signedSquareEnd (F.comp (halfSquare true)) 0 ∧
      signedSquareEnd (F.comp (halfSquare true)) 1 = signedSquareEnd F 1 := by
  refine ⟨ContinuousMap.ext fun t ↦ ?_, ContinuousMap.ext fun t ↦ ?_,
    ContinuousMap.ext fun t ↦ ?_⟩
  · change F (halfInterval false 0, t) = F (0, t)
    rw [halfInterval_false_zero]
  · change F (halfInterval false 1, t) = F (halfInterval true 0, t)
    rw [halfInterval_false_one, halfInterval_true_zero]
  · change F (halfInterval true 1, t) = F (1, t)
    rw [halfInterval_true_one]

private theorem squareMapClass_eq_signedSquareClass (L : Fin 2 → Set Y) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L 0) (hUpper : ∀ s, F (s, 1) ∈ L 1) :
    squareMapClass L F hLower hUpper = signedSquareClass L 0 1 F hLower hUpper := by
  simp only [squareMapClass, signedSquareClass, areaChain, edgeChain, map_sub,
    chainComplexMap_squareSimplexChain]
  rfl

private theorem map_squareMapClass_eq_signedSquareClass (L : O → Set Y) (a b : O)
    (F : C(Square, Y)) (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b) :
    PolygonClass.map (L ∘ ![a,b]) L (TopCat.ofHom (ContinuousMap.id Y)) ![a,b]
        (fun _ _ hx ↦ hx) (squareMapClass (L ∘ ![a,b]) F hLower hUpper) =
      signedSquareClass L a b F hLower hUpper := by
  rw [squareMapClass_eq_signedSquareClass]
  exact signedSquareClass_map (L ∘ ![a,b]) L 0 1 F hLower hUpper
    (TopCat.ofHom (ContinuousMap.id Y)) ![a,b] (fun _ _ hx ↦ hx)

/-- A vertical cut of the actual square adds its signed integral classes.
The two source labels are retained by subdivision and then mapped to their
original target labels. The target may identify the two labels. -/
theorem signedSquareClass_subdivision (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b) :
    signedSquareClass L a b F hLower hUpper =
      signedSquareClass L a b (F.comp (halfSquare false))
        (signedSquareHalf_lower L a F hLower false) (signedSquareHalf_upper L b F hUpper false) +
      signedSquareClass L a b (F.comp (halfSquare true))
        (signedSquareHalf_lower L a F hLower true) (signedSquareHalf_upper L b F hUpper true) := by
  let ρ : Fin 2 → O := ![a,b]
  let P := PolygonClass.map (L ∘ ρ) L (TopCat.ofHom (ContinuousMap.id Y)) ρ (fun _ _ hx ↦ hx)
  have h : P (squareMapClass (L ∘ ρ) F hLower hUpper) =
      P (squareMapClass (L ∘ ρ) (F.comp (halfSquare false))
        (signedSquareHalf_lower L a F hLower false) (signedSquareHalf_upper L b F hUpper false)) +
      P (squareMapClass (L ∘ ρ) (F.comp (halfSquare true))
        (signedSquareHalf_lower L a F hLower true) (signedSquareHalf_upper L b F hUpper true)) := by
    simpa only [map_add] using congrArg (fun c : PolygonClass (TopCat.of Y) (L ∘ ρ) ↦ P c)
      (squareMapClass_subdivision (L ∘ ρ) F hLower hUpper)
  refine (map_squareMapClass_eq_signedSquareClass L a b F hLower hUpper).symm.trans (h.trans ?_)
  exact congrArg₂ (· + ·)
    (map_squareMapClass_eq_signedSquareClass L a b _
      (signedSquareHalf_lower L a F hLower false) (signedSquareHalf_upper L b F hUpper false))
    (map_squareMapClass_eq_signedSquareClass L a b _
      (signedSquareHalf_lower L a F hLower true) (signedSquareHalf_upper L b F hUpper true))

end JainFirst.Floer
