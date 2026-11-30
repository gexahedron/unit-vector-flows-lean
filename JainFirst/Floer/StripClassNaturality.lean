module

public import JainFirst.Floer.StripClass
public import JainFirst.Floer.Cards.ClassInvariant2Map
public import JainFirst.StripRelativeClassSquare
import all JainFirst.Floer.StripClass
import all JainFirst.RelativeEvaluation
import all JainFirst.StripRelativeClassSquare

/-! Naturality of the actual two-triangle strip class, with both boundary labels
and open chord ends retained. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem map_simplexChain {X Y : TopCat.{0}}
    (f : X ⟶ Y) {n : ℕ} (s : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ).f n (simplexChain s) =
      simplexChain (f.hom.comp s) :=
  chainComplexMap_squareSimplexChain f s

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  {A : StripData formA} {B : StripData formB}
  {L₀ L₁ : Set M} {K₀ K₁ : Set N}
  {x y : HamiltonianChord A L₀ L₁} {z w : HamiltonianChord B K₀ K₁}

/-- A continuous map of the actual compactified strips pushes forward the full
integral class. The proof maps the two triangles and the two labelled side chains. -/
theorem Strip.polygonClass_naturality (u : Strip A x y) (v : Strip B z w)
    (f : C(M, N))
    (hf : ∀ i, MapsTo f (stripLabels L₀ L₁ i) (stripLabels K₀ K₁ i))
    (hmap : ∀ q, f (u.map q) = v.map q) :
    PolygonClass.map (stripLabels L₀ L₁) (stripLabels K₀ K₁)
      (TopCat.ofHom f) id hf u.polygonClass = v.polygonClass := by
  have hlow :
      (PolygonClass.labelRestriction (stripLabels L₀ L₁) (stripLabels K₀ K₁)
        (TopCat.ofHom f) id hf false).hom.comp (lowerSide u) = lowerSide v := by
    ext q
    exact hmap (coordinate 1 q, chordStart)
  have hupp :
      (PolygonClass.labelRestriction (stripLabels L₀ L₁) (stripLabels K₀ K₁)
        (TopCat.ofHom f) id hf true).hom.comp (upperSide u) = upperSide v := by
    ext q
    exact hmap (coordinate 1 q, chordFinish)
  have htri (T : C(StdSimplex ℝ (Fin 3), ChordInterval × ChordInterval)) :
      f.comp (u.map.comp T) = v.map.comp T := by
    ext q
    exact hmap (T q)
  unfold Strip.polygonClass
  rw [PolygonClass.map_ofChains]
  simp only [map_sub]
  rw [map_simplexChain (TopCat.ofHom f) (u.map.comp lowerTriangle),
    map_simplexChain (TopCat.ofHom f) (u.map.comp upperTriangle)]
  rw [PolygonClass.labelledMap_side (X := TopCat.of M) (Y := TopCat.of N),
    PolygonClass.labelledMap_side (X := TopCat.of M) (Y := TopCat.of N)]
  rw [map_simplexChain
    (PolygonClass.labelRestriction (stripLabels L₀ L₁) (stripLabels K₀ K₁)
      (TopCat.ofHom f) id hf false) (lowerSide u),
    map_simplexChain
    (PolygonClass.labelRestriction (stripLabels L₀ L₁) (stripLabels K₀ K₁)
      (TopCat.ofHom f) id hf true) (upperSide u)]
  simp only [hlow, hupp, htri, id_eq, TopCat.hom_ofHom]

end JainFirst.Floer
