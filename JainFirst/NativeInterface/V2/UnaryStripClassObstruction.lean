module

public import JainFirst.NativeInterface.V2.Milestones
public import JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.NativeInterface.V2.Milestones
import all JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.Floer.StripClass
import all JainFirst.RelativeEvaluation

/-! The native open class retains literal integral end chains. Reversal of an
output simplex in the filled disc differs from the signed output simplex in
the strip triangulation, as already detected by ambient simplex augmentation. -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped ContDiff Manifold Simplicial

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

private def ambientSimplexAugmentation (M : Type) [TopologicalSpace M] (n : ℕ) :
    (Cₛ M).X n ⟶ Zₘ :=
  (TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan Zₘ n |>.desc
    (Cofan.mk Zₘ (fun _ ↦ 𝟙 Zₘ))

private theorem ambientSimplexAugmentation_simplexChain {M : Type} [TopologicalSpace M]
    {n : ℕ} (f : C(StdSimplex ℝ (Fin (n + 1)), M)) :
    (ambientSimplexAugmentation M n).hom (simplexChain f) = 1 := by
  let S := TopCat.toSSet.obj (TopCat.of M)
  let x : S _⦋n⦌ := ((TopCat.of M).toSSetObjEquiv _).symm f
  have h : S.ιChainComplex (R := Zₘ) x ≫ ambientSimplexAugmentation M n = 𝟙 Zₘ :=
    (S.isColimitChainComplexXCofan Zₘ n).fac _ ⟨x⟩
  rw [show simplexChain f = S.ιChainComplex (R := Zₘ) x 1 from rfl,
    ← ModuleCat.comp_apply, h]
  rfl

private theorem ambientSimplexAugmentation_d_simplexChain
    {M : Type} [TopologicalSpace M] (f : C(StdSimplex ℝ (Fin 3), M)) :
    (ambientSimplexAugmentation M 1).hom ((Cₛ M).d 2 1 (simplexChain f)) = 1 := by
  have h : (Cₛ M).d 2 1 (simplexChain f) =
      simplexChain (f.comp (simplexFace 0)) - simplexChain (f.comp (simplexFace 1)) +
        simplexChain (f.comp (simplexFace 2)) :=
    d_squareSimplexChain_two (X := TopCat.of M) f
  rw [h, map_add, map_sub,
    ambientSimplexAugmentation_simplexChain (f.comp (simplexFace 0)),
    ambientSimplexAugmentation_simplexChain (f.comp (simplexFace 1)),
    ambientSimplexAugmentation_simplexChain (f.comp (simplexFace 2))]
  norm_num

private theorem ambientSimplexAugmentation_labelledInclusion {M O : Type}
    [TopologicalSpace M] (L : O → Set M) (i : O)
    (f : C(StdSimplex ℝ (Fin 2), L i)) :
    (ambientSimplexAugmentation M 1).hom ((labelledInclusion (TopCat.of M) L).f 1
      (PolygonClass.side (X := TopCat.of M) L i 1 (simplexChain f))) = 1 := by
  let g := TopCat.ofHom (ContinuousMap.subtypeVal (L i))
  have h : (labelledInclusion (TopCat.of M) L).f 1
      (PolygonClass.side (X := TopCat.of M) L i 1 (simplexChain f)) =
      simplexChain (g.hom.comp f) := by
    rw [← ModuleCat.comp_apply (PolygonClass.side (X := TopCat.of M) L i 1),
      PolygonClass.side_labelledInclusion]
    exact chainComplexMap_squareSimplexChain g f
  rw [h, ambientSimplexAugmentation_simplexChain]

/-- Sum the coefficients of the ambient end simplices of an actual open class. -/
def unaryBoundaryAugmentation {M O : Type} [TopologicalSpace M] (L : O → Set M)
    (B : ↥(PolygonClass (TopCat.of M) L)) : ℤ :=
  (ambientSimplexAugmentation M 1).hom
    ((sndX (labelledInclusion (TopCat.of M) L) 1).hom
      (PolygonClass.boundary (X := TopCat.of M) L B))

private theorem unaryBoundaryAugmentation_of_boundary {M O : Type} [TopologicalSpace M]
    (L : O → Set M) (B : ↥(PolygonClass (TopCat.of M) L)) (c : (Cₛ M).X 1)
    (l : (labelledChains (TopCat.of M) L).X 0)
    (h : PolygonClass.boundary (X := TopCat.of M) L B =
      (inrX (labelledInclusion (TopCat.of M) L) 1).hom c +
      (inlX (labelledInclusion (TopCat.of M) L) 0 1 rfl).hom l) :
    unaryBoundaryAugmentation L B = (ambientSimplexAugmentation M 1).hom c := by
  let j := labelledInclusion (TopCat.of M) L
  have hc : (sndX j 1).hom ((inrX j 1).hom c) = c :=
    ConcreteCategory.congr_hom (inrX_sndX j 1) c
  have hl : (sndX j 1).hom ((inlX j 0 1 rfl).hom l) = 0 :=
    ConcreteCategory.congr_hom (inlX_sndX j 0 1 rfl) l
  change (ambientSimplexAugmentation M 1).hom
    ((sndX j 1).hom (PolygonClass.boundary (X := TopCat.of M) L B)) = _
  rw [h, map_add, show labelledInclusion (TopCat.of M) L = j from rfl, hc, hl, add_zero]

set_option maxHeartbeats 5000000 in
private theorem unaryBoundaryAugmentation_ofChains {M O : Type} [TopologicalSpace M]
    (L : O → Set M) (c : (Cₛ M).X 2) (l : (labelledChains (TopCat.of M) L).X 1) :
    unaryBoundaryAugmentation L (PolygonClass.ofChains (X := TopCat.of M) L c l) =
      (ambientSimplexAugmentation M 1).hom
        ((Cₛ M).d 2 1 c - (labelledInclusion (TopCat.of M) L).f 1 l) := by
  apply unaryBoundaryAugmentation_of_boundary L
    (PolygonClass.ofChains (X := TopCat.of M) L c l)
    ((Cₛ M).d 2 1 c - (labelledInclusion (TopCat.of M) L).f 1 l)
    ((labelledChains (TopCat.of M) L).d 1 0 l)
  exact PolygonClass.boundary_ofChains (X := TopCat.of M) L c l

/-- Ambient end-chain augmentation adds under class addition. -/
theorem unaryBoundaryAugmentation_add {M O : Type} [TopologicalSpace M]
    (L : O → Set M) (B C : ↥(PolygonClass (TopCat.of M) L)) :
    unaryBoundaryAugmentation L (B + C) =
      unaryBoundaryAugmentation L B + unaryBoundaryAugmentation L C := by
  unfold unaryBoundaryAugmentation
  simp only [map_add]

/-- A genuine closed relative disc has zero end-chain augmentation. -/
theorem unaryBoundaryAugmentation_disc {M O : Type} [TopologicalSpace M]
    (L : O → Set M) (i : O)
    (B : ↥((TopPair.ofSubset (X := TopCat.of M) (L i)).singularHomology Zₘ 2)) :
    unaryBoundaryAugmentation L (PolygonClass.disc (X := TopCat.of M) L i B) = 0 := by
  unfold unaryBoundaryAugmentation
  rw [PolygonClass.boundary_disc, map_zero, map_zero]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (L : O → Set M)

/-- Each actual oriented end arc of a filled polygon contributes one ambient
singular simplex, including the interval with reversed time. -/
theorem unaryBoundaryAugmentation_filled {n : ℕ} {d : PolygonDomain n} {Q : PolygonData d form}
    {P : PolygonExpansion Q} (label : Fin (n + 1) → O)
    {chord : Fin (n + 1) → C(ChordInterval, M)}
    (u : FilledPolygon P (L ∘ label) chord) :
    unaryBoundaryAugmentation L (u.polygonClassWithLabels L label) = (n : ℤ) + 1 := by
  have h := P.boundary_conedClass L label u.map u.sideMap (fun _ _ ↦ rfl)
  rw [← u.polygonClassWithLabels_eq_conedClass L label] at h
  rw [unaryBoundaryAugmentation_of_boundary L _ _ _ h, map_sum]
  trans ∑ _ : Fin (n + 1), (1 : ℤ)
  · exact Finset.sum_congr rfl fun i _ ↦ ambientSimplexAugmentation_simplexChain (n := 1)
      (u.map.comp (boundaryInclusion.comp ((boundaryArc (P.beginAngle i) (P.endAngle i)).comp
        orientedEdge)))
  · simp

variable {L} (D : Geometry (form := form) L) (a b : O)
  {input output : D.Generators a b}

/-- The native square uses opposite coefficients at its two ends. -/
theorem unaryBoundaryAugmentation_strip (u : Strip input output) :
    unaryBoundaryAugmentation L (stripClassWithLabels D a b u) = 0 := by
  let lo : C(StdSimplex ℝ (Fin 2), L a) :=
    ⟨fun q ↦ ⟨u.map (simplexTime q, chordStart), u.atLower _⟩,
      (u.map.continuous.comp (simplexTime.continuous.prodMk continuous_const)).subtype_mk _⟩
  let hi : C(StdSimplex ℝ (Fin 2), L b) :=
    ⟨fun q ↦ ⟨u.map (simplexTime q, chordFinish), u.atUpper _⟩,
      (u.map.continuous.comp (simplexTime.continuous.prodMk continuous_const)).subtype_mk _⟩
  dsimp only [stripClassWithLabels]
  change unaryBoundaryAugmentation L (PolygonClass.ofChains (X := TopCat.of M) L
    (simplexChain (u.map.comp lowerTriangle) - simplexChain (u.map.comp upperTriangle))
    ((PolygonClass.side (X := TopCat.of M) L a 1).hom (simplexChain lo) -
      (PolygonClass.side (X := TopCat.of M) L b 1).hom (simplexChain hi))) = 0
  rw [unaryBoundaryAugmentation_ofChains]
  simp only [map_sub]
  rw [ambientSimplexAugmentation_d_simplexChain (u.map.comp lowerTriangle),
    ambientSimplexAugmentation_d_simplexChain (u.map.comp upperTriangle),
    ambientSimplexAugmentation_labelledInclusion L a lo,
    ambientSimplexAugmentation_labelledInclusion L b hi]
  norm_num

/-- The raw coned unary class differs from the signed strip class even
for constant Hamiltonian chords. -/
theorem filledUnaryRawClass_ne_stripClassWithLabels
    {d : PolygonDomain 1} {Q : PolygonData d form} {P : PolygonExpansion Q}
    (label : Fin 2 → O) {chord : Fin 2 → C(ChordInterval, M)}
    (u : FilledPolygon P (L ∘ label) chord)
    (v : Strip input output) :
    u.polygonClassWithLabels L label ≠ stripClassWithLabels D a b v := by
  intro h
  have he := congrArg (unaryBoundaryAugmentation L) h
  rw [unaryBoundaryAugmentation_filled, unaryBoundaryAugmentation_strip] at he
  norm_num at he

/-- The realization on a fibre using the raw coned convention can hold
only if that fibre is empty. -/
theorem isEmpty_unaryConfiguration_of_UnaryStripRealization
    (h : UnaryStripRealization D a b)
    (hRaw : ∀ u : D.Configurations ![a, b] (unaryInputs D a b input) output,
      D.configurationClass ![a, b] (unaryInputs D a b input) output u =
        u.val.2.polygonClassWithLabels L (FloerGeometry.sideLabels ![a, b])) :
    IsEmpty (D.Configurations ![a, b] (unaryInputs D a b input) output) := by
  constructor
  intro u
  obtain ⟨e, he⟩ := h input output
  obtain ⟨v, _, _, hClass, _⟩ := he u
  exact filledUnaryRawClass_ne_stripClassWithLabels D a b _ u.val.2 v.val
    ((hRaw u).symm.trans hClass)

end JainFirst.NativeInterface.V2
