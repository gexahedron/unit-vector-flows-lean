module

public import JainFirst.Pairwise.NativeCylindricalGraphModuli
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.Floer.Cards.PolygonMapDisc
import all JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.Floer.StripClassCore

/-!
# Original integral end classes and weighted counts under full-dart assembly

The signed labelled class includes both open chord ends.  Its naturality is
proved from the actual compactified strip map.  Thus restriction of one
evaluation preserves the original weights and the complete isolated counts.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.SplitProduct NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxErrors 1

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  (L₀ L₁ : Set (Dart E → UnitSphere))

local notation "LC" => stripLabels (compactSupport edge L₀) (compactSupport edge L₁)
local notation "LF" => stripLabels L₀ L₁

omit [Fintype E] in
/-- The literal full ambient map preserves the original two boundary labels separately. -/
theorem assemble_labels : ∀ i : Bool,
    MapsTo (assemble edge) (LC i) (LF i) := by
  intro i
  cases i <;> exact fun _ hp ↦ hp

/-- Pushforward of original integral labelled classes, not an exponent-only comparison. -/
def fullClassMap :
    PolygonClass (TopCat.of (Compact edge)) LC ⟶
      PolygonClass (TopCat.of (Dart E → UnitSphere)) LF :=
  PolygonClass.map (X := TopCat.of (Compact edge))
    (Y := TopCat.of (Dart E → UnitSphere)) LC LF
    (TopCat.ofHom (assembleC edge)) id (assemble_labels edge L₀ L₁)

/-- The evaluation is the restriction of the same original full-dart evaluation. -/
def compactEvaluation {Z : Type} [AddCommGroup Z] [Module ℤ Z]
    (eval : PolygonClass (TopCat.of (Dart E → UnitSphere)) LF →ₗ[ℤ] Z) :
    PolygonClass (TopCat.of (Compact edge)) LC →ₗ[ℤ] Z :=
  eval.comp (fullClassMap edge L₀ L₁).hom

variable (P : StripData (sphereProductForm (Dart E)))
  (hP : ∀ t x, P.hamiltonian (t, x) = 0)
  {input output : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁)}

local notation "ia" => fullChord edge P hP L₀ L₁ input
local notation "ib" => fullChord edge P hP L₀ L₁ output

/-- Naturality retains the entire signed square class of the original strip. -/
theorem fullStrip_polygonClass (u : Strip (compactData edge P) input output) :
    (fullStrip edge P hP L₀ L₁ u).polygonClass = fullClassMap edge L₀ L₁ u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
  symm
  exact signedSquareClass_map _ _ false true u.map u.atLower u.atUpper
    (TopCat.ofHom (assembleC edge)) id (assemble_labels edge L₀ L₁)

theorem moduliHomeomorph_polygonClass (q : StripModuli input output) :
    (moduliHomeomorph edge P hP L₀ L₁ q).polygonClass =
      fullClassMap edge L₀ L₁ q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u => exact fullStrip_polygonClass edge L₀ L₁ P hP u.val

variable {Z K : Type} [AddCommGroup Z] [CommRing K]
  (eval : PolygonClass (TopCat.of (Dart E → UnitSphere))
    (stripLabels L₀ L₁) →ₗ[ℤ] Z)
  (χ : Multiplicative Z →* Kˣ)

theorem moduliHomeomorph_weight (q : StripModuli input output) :
    (χ (Multiplicative.ofAdd
      (eval (moduliHomeomorph edge P hP L₀ L₁ q).polygonClass)) : K) =
      (χ (Multiplicative.ofAdd ((compactEvaluation edge L₀ L₁ eval) q.polygonClass)) : K) := by
  rw [moduliHomeomorph_polygonClass]
  rfl

/-- Equality of the actual finite isolated weighted counts; no count equality is supplied. -/
theorem isolated_weighted_count [Fintype (IsolatedStrip input output)]
    [Fintype (IsolatedStrip ia ib)] :
    (∑ q : IsolatedStrip ia ib, (χ (Multiplicative.ofAdd (eval q.val.polygonClass)) : K)) =
      ∑ q : IsolatedStrip input output,
        (χ (Multiplicative.ofAdd ((compactEvaluation edge L₀ L₁ eval) q.val.polygonClass)) : K) := by
  let e := (isolatedStripHomeomorph edge P hP L₀ L₁ (x := input) (y := output)).toEquiv
  calc
    _ = ∑ q : IsolatedStrip input output,
        (χ (Multiplicative.ofAdd (eval (e q).val.polygonClass)) : K) := (e.sum_comp _).symm
    _ = _ := Finset.sum_congr rfl fun q _ ↦
      moduliHomeomorph_weight edge L₀ L₁ P hP eval χ q.val

/-- The full count exists from finiteness of the compact end alone. -/
def fullWeightedCount [Fintype (IsolatedStrip input output)] : K := by
  letI : Fintype (IsolatedStrip ia ib) := Fintype.ofEquiv _
    (isolatedStripHomeomorph edge P hP L₀ L₁).toEquiv
  exact ∑ q : IsolatedStrip ia ib, (χ (Multiplicative.ofAdd (eval q.val.polygonClass)) : K)

theorem fullWeightedCount_eq [Fintype (IsolatedStrip input output)] :
    fullWeightedCount edge L₀ L₁ P hP (input := input) (output := output) eval χ =
      ∑ q : IsolatedStrip input output,
        (χ (Multiplicative.ofAdd ((compactEvaluation edge L₀ L₁ eval) q.val.polygonClass)) : K) := by
  let : Fintype (IsolatedStrip ia ib) := Fintype.ofEquiv _
    (isolatedStripHomeomorph edge P hP L₀ L₁ (x := input) (y := output)).toEquiv
  exact isolated_weighted_count edge L₀ L₁ P hP eval χ

end JainFirst.Pairwise.NativeCylindricalGraph
