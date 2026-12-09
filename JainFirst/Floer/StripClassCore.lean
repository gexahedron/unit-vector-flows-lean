module

public import JainFirst.Floer.StripCore
public import JainFirst.RelativeEvaluationCore

/-!
# The class of a strip with chords

The compactified strip is oriented by its length and time coordinates. Its two
triangles are taken with opposite signs so that the chosen singular simplices
along the common diagonal cancel as chains.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Set TauCeti
open scoped ContDiff Manifold Simplicial

namespace JainFirst.Floer

local notation "IntCoeffs" => ModuleCat.of ℤ ℤ
local notation "Chains" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) IntCoeffs

variable {M : Type} [TopologicalSpace M]

/-- The integral singular chain carried by a single simplex. -/
def simplexChain {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 1)), M)) :
    ↥((Chains M).X n) :=
  ((TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
    (((TopCat.of M).toSSetObjEquiv _).symm f) (R := IntCoeffs)).hom 1

private def coordinate {n : ℕ} (i : Fin (n + 1)) :
    C(StdSimplex ℝ (Fin (n + 1)), ChordInterval) :=
  ⟨fun x ↦ ⟨x.weights i, x.weights_nonneg i, x.weights_apply_le_one i⟩,
    (StdSimplex.continuous_weights_apply ℝ i).subtype_mk _⟩

private def reverseCoordinate {n : ℕ} (i : Fin (n + 1)) :
    C(StdSimplex ℝ (Fin (n + 1)), ChordInterval) :=
  ⟨fun x ↦ ⟨1 - x.weights i, sub_nonneg.mpr (x.weights_apply_le_one i),
      sub_le_self _ (x.weights_nonneg i)⟩,
    (continuous_const.sub (StdSimplex.continuous_weights_apply ℝ i)).subtype_mk _⟩

/-- The affine triangle with vertices bottom left, bottom right and top right. -/
def lowerTriangle : C(StdSimplex ℝ (Fin 3), ChordInterval × ChordInterval) :=
  (reverseCoordinate 0).prodMk (coordinate 2)

/-- The affine triangle with vertices bottom left, top left and top right. -/
def upperTriangle : C(StdSimplex ℝ (Fin 3), ChordInterval × ChordInterval) :=
  (coordinate 2).prodMk (reverseCoordinate 0)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The two labelled sides of a strip, retaining the labels even at a self-pair. -/
@[expose]
def stripLabels (L₀ L₁ : Set M) (b : Bool) : Set M :=
  Bool.rec L₀ L₁ b

private def lowerSide (u : Strip D input output) : C(StdSimplex ℝ (Fin 2), L₀) :=
  ⟨fun t ↦ ⟨u.map (coordinate 1 t, ⟨0, by simp⟩), u.atLower _⟩,
    (u.map.continuous.comp ((coordinate 1).continuous.prodMk continuous_const)).subtype_mk _⟩

private def upperSide (u : Strip D input output) : C(StdSimplex ℝ (Fin 2), L₁) :=
  ⟨fun t ↦ ⟨u.map (coordinate 1 t, ⟨1, by simp⟩), u.atUpper _⟩,
    (u.map.continuous.comp ((coordinate 1).continuous.prodMk continuous_const)).subtype_mk _⟩

/-- The integral class of the compactified strip, with the two chord ends left open
in the labelled relative chain complex. -/
def Strip.polygonClass (u : Strip D input output) :
    ↥(PolygonClass (TopCat.of M) (stripLabels L₀ L₁)) := by
  let labels := stripLabels L₀ L₁
  let lo : ↥((Chains (labels false)).X 1) := simplexChain (lowerSide u)
  let hi : ↥((Chains (labels true)).X 1) := simplexChain (upperSide u)
  exact PolygonClass.ofChains (X := TopCat.of M) labels
    (simplexChain (u.map.comp lowerTriangle) - simplexChain (u.map.comp upperTriangle))
    (PolygonClass.side (X := TopCat.of M) labels false 1 lo -
      PolygonClass.side (X := TopCat.of M) labels true 1 hi)

end JainFirst.Floer
