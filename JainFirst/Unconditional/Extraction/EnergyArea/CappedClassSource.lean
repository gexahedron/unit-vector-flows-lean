module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedClassPrisms
public import JainFirst.Floer.Cards.ClassInvariant2Comparison
public import JainFirst.Floer.Cards.ClassInvariant3Collars
public import JainFirst.Floer.NormalizedPolygonClass
import all JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-!
# Comparing a recap with the expanded polygon source

The target disc and each of its distinct labelled side arcs are contractible.
There the degree-two class is determined by its actual boundary. Comparing
the boundaries yields the correction prisms over the rescheduled end arcs,
which then push forward to prisms through the oriented chords.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ
local notation "CD" => closedDisc
local notation "CI" => ChordInterval

variable {n : ℕ}

private def fanChain (s e : Fin (n + 1) → C(CI, discBoundary)) : (Cₛ CD).X 2 :=
  ∑ i, (simplexChain (boundarySector (s i)) + simplexChain (boundarySector (e i)))

private theorem fanChain_boundary (s e : Fin (n + 1) → C(CI, discBoundary))
    (h₀ : ∀ i, s i 0 = e ((finRotate (n + 1)).symm i) 1) (h₁ : ∀ i, s i 1 = e i 0) :
    (Cₛ CD).d 2 1 (fanChain s e) =
      ∑ i, (simplexChain (boundaryInclusion.comp ((s i).comp orientedEdge)) +
        simplexChain (boundaryInclusion.comp ((e i).comp orientedEdge))) := by
  classical
  simp only [fanChain, map_sum, map_add, d_simplexChain_boundarySector, h₀, h₁]
  have hsum := Equiv.sum_comp (finRotate (n + 1)).symm
    (fun i ↦ simplexChain (radialEdge (e i 1)))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum]
  abel

variable {Y W O V : Type} [TopologicalSpace Y] [TopologicalSpace W]

/-- Cone the chosen positive boundary arcs, retaining only the sides with labels. -/
def cappedFanClass (s e : Fin (n + 1) → C(CI, discBoundary)) (A : O → Set Y)
    (label : Fin (n + 1) → O) (F : C(CD, Y)) (S : ∀ i, C(CI, A (label i))) :
    PolygonClass (TopCat.of Y) A :=
  PolygonClass.ofChains (X := TopCat.of Y) A ((𝔐 F).f 2 (fanChain s e))
    (∑ i, PolygonClass.side (X := TopCat.of Y) A (label i) 1
      (simplexChain ((S i).comp orientedEdge)))

/-- The ambient part is the sum of the mapped sector simplices. -/
theorem cappedFanClass_eq_ofChains (s e : Fin (n + 1) → C(CI, discBoundary))
    (A : O → Set Y) (label : Fin (n + 1) → O) (F : C(CD, Y))
    (S : ∀ i, C(CI, A (label i))) :
    cappedFanClass s e A label F S =
      PolygonClass.ofChains (X := TopCat.of Y) A
        (∑ i, (simplexChain (F.comp (boundarySector (s i))) +
          simplexChain (F.comp (boundarySector (e i)))))
        (∑ i, PolygonClass.side (X := TopCat.of Y) A (label i) 1
          (simplexChain ((S i).comp orientedEdge))) := by
  unfold cappedFanClass fanChain
  have hmap (a : C(StdSimplex ℝ (Fin 3), CD)) :
      (𝔐 F).f 2 (simplexChain a) = simplexChain (F.comp a) :=
    chainComplexMap_squareSimplexChain _ _
  simp only [map_sum, map_add, hmap]

private theorem boundary_cappedFanClass (s e : Fin (n + 1) → C(CI, discBoundary))
    (h₀ : ∀ i, s i 0 = e ((finRotate (n + 1)).symm i) 1) (h₁ : ∀ i, s i 1 = e i 0)
    (A : O → Set Y) (label : Fin (n + 1) → O) (F : C(CD, Y))
    (S : ∀ i, C(CI, A (label i)))
    (hs : ∀ i t, (S i t : Y) = F (boundaryInclusion (s i t))) :
    PolygonClass.boundary (X := TopCat.of Y) A (cappedFanClass s e A label F S) =
      inrX (labelledInclusion (TopCat.of Y) A) 1
        (∑ i, simplexChain (F.comp (boundaryInclusion.comp ((e i).comp orientedEdge)))) +
      inlX (labelledInclusion (TopCat.of Y) A) 0 1 rfl
        (∑ i, PolygonClass.side (X := TopCat.of Y) A (label i) 0
          (simplexChain (ContinuousMap.const _ (S i 1)) -
            simplexChain (ContinuousMap.const _ (S i 0)))) := by
  have hc := ConcreteCategory.congr_hom ((𝔐 F).comm 2 1) (fanChain s e)
  have he (i : Fin (n + 1)) :
      (ContinuousMap.subtypeVal (A (label i))).comp ((S i).comp orientedEdge) =
        F.comp (boundaryInclusion.comp ((s i).comp orientedEdge)) := by
    ext t
    exact hs i (orientedEdge t)
  rw [cappedFanClass, PolygonClass.boundary_ofChains]
  rw [show (Cₛ Y).d 2 1 ((𝔐 F).f 2 (fanChain s e)) =
    (𝔐 F).f 1 ((Cₛ CD).d 2 1 (fanChain s e)) from hc, fanChain_boundary s e h₀ h₁]
  simp only [map_sum, map_add]
  have hinc (i : Fin (n + 1)) := inclusion_side_simplex A (label i) (S i)
  have hd (i : Fin (n + 1)) := side_d A (label i) (simplexChain ((S i).comp orientedEdge))
  simp only [hinc, hd, d_simplexChain_path, he]
  have hmap (a : C(CI, discBoundary)) :
      (𝔐 F).f 1 (simplexChain (boundaryInclusion.comp (a.comp orientedEdge))) =
        simplexChain (F.comp (boundaryInclusion.comp (a.comp orientedEdge))) :=
    chainComplexMap_squareSimplexChain _ _
  simp only [hmap, Finset.sum_add_distrib, add_sub_cancel_left, map_sum]

private theorem cappedFanClass_map (s e : Fin (n + 1) → C(CI, discBoundary))
    (A : O → Set Y) (B : V → Set W) (label : Fin (n + 1) → O)
    (F : C(CD, Y)) (S : ∀ i, C(CI, A (label i)))
    (f : TopCat.of Y ⟶ TopCat.of W) (ρ : O → V)
    (hf : ∀ i, MapsTo f (A i) (B (ρ i))) :
    PolygonClass.map A B f ρ hf (cappedFanClass s e A label F S) =
      cappedFanClass s e B (ρ ∘ label) (f.hom.comp F)
        (fun i ↦ (PolygonClass.labelRestriction A B f ρ hf (label i)).hom.comp (S i)) := by
  simp only [cappedFanClass, PolygonClass.map_ofChains]
  apply congrArg₂ (PolygonClass.ofChains (X := TopCat.of W) B)
  · change ((𝔐 f.hom).f 2) (((𝔐 F).f 2) (fanChain s e)) = _
    rw [← ModuleCat.comp_apply, SSet.chainComplexMap_f_comp, ← Functor.map_comp]
    rfl
  · simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [PolygonClass.labelledMap_side A B f ρ hf (label i) 1]
    apply congrArg (PolygonClass.side (X := TopCat.of W) B (ρ (label i)) 1)
    exact chainComplexMap_squareSimplexChain _ _

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}

private theorem cappedFanClass_source (Q : PolygonExpansion D)
    (s e : Fin (n + 1) → C(CI, discBoundary))
    (h₀ : ∀ i, s i 0 = e ((finRotate (n + 1)).symm i) 1) (h₁ : ∀ i, s i 1 = e i 0)
    (f : C(CD, CD)) (S : ∀ i, C(CI, Q.sideSet i))
    (hs : ∀ i t, (S i t : CD) = f (boundaryInclusion (s i t)))
    (ρ : Fin (n + 1) → C(CI, CI)) (hρ₀ : ∀ i, ρ i 0 = 0) (hρ₁ : ∀ i, ρ i 1 = 1)
    (he : ∀ i t, f (boundaryInclusion (e i t)) = Q.endBoundary i (ρ i t)) :
    cappedFanClass s e Q.sideSet id f S =
      Q.conedClass Q.sideSet id (ContinuousMap.id CD) Q.sideParam +
        ∑ i, capTimeCorrectionClass Q.sideSet (Q.endBoundary i) (ρ i) := by
  have hStart (i : Fin (n + 1)) : S i 0 = Q.sideParam i 0 := by
    apply Subtype.ext
    rw [hs, h₀, he, hρ₁]
    exact (congrArg boundaryInclusion (Q.sideArc_zero i)).symm
  have hEnd (i : Fin (n + 1)) : S i 1 = Q.sideParam i 1 := by
    apply Subtype.ext
    rw [hs, h₁, he, hρ₀]
    exact (congrArg boundaryInclusion (Q.sideArc_one i)).symm
  have hPath (i : Fin (n + 1)) :
      f.comp (boundaryInclusion.comp ((e i).comp orientedEdge)) =
        ((Q.endBoundary i).comp (ρ i)).comp orientedEdge :=
    ContinuousMap.ext fun t ↦ he i (orientedEdge t)
  have hOld (i : Fin (n + 1)) :
      (ContinuousMap.id CD).comp (boundaryInclusion.comp
        ((boundaryArc (Q.beginAngle i) (Q.endAngle i)).comp orientedEdge)) =
      (Q.endBoundary i).comp orientedEdge := ContinuousMap.ext fun _ ↦ rfl
  apply polygonClass_boundary_injective_of_contractibleSpace (X := TopCat.of CD) Q.sideSet
  rw [map_add, map_sum, boundary_cappedFanClass s e h₀ h₁ Q.sideSet id f S hs,
    Q.boundary_conedClass Q.sideSet id (ContinuousMap.id CD) Q.sideParam (fun _ _ ↦ rfl)]
  have hc (i : Fin (n + 1)) :=
    capTimeCorrectionClass_boundary Q.sideSet (Q.endBoundary i) (ρ i) (hρ₀ i) (hρ₁ i)
  have hEnds : (∑ i, PolygonClass.side (X := TopCat.of CD) Q.sideSet (id i) 0
      (simplexChain (ContinuousMap.const _ (S i 1)) -
        simplexChain (ContinuousMap.const _ (S i 0)))) =
      ∑ i, PolygonClass.side (X := TopCat.of CD) Q.sideSet (id i) 0
        (simplexChain (ContinuousMap.const _ (Q.sideParam i 1)) -
          simplexChain (ContinuousMap.const _ (Q.sideParam i 0))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hStart i, hEnd i]
  erw [hEnds]
  simp only [hPath, hOld, hc, map_sum, map_sub, Finset.sum_sub_distrib]
  abel

/-- A recap composed with a side-preserving change of source has the
expanded map's coned class plus the ambient prisms for its endpoint-preserving
cap schedules. The end parameter is counterclockwise, including at the output. -/
theorem PolygonExpansion.cappedFanClass_eq_add_capTimeCorrection
    (Q : PolygonExpansion D) (A : O → Set M) (label : Fin (n + 1) → O)
    (U : C(CD, M)) (T : ∀ i, C(CI, A (label i)))
    (hT : ∀ i t, (T i t : M) = U (boundaryInclusion (Q.sideArc i t)))
    (s e : Fin (n + 1) → C(CI, discBoundary))
    (h₀ : ∀ i, s i 0 = e ((finRotate (n + 1)).symm i) 1) (h₁ : ∀ i, s i 1 = e i 0)
    (f : C(CD, CD)) (hside : ∀ i t, f (boundaryInclusion (s i t)) ∈ Q.sideSet i)
    (ρ : Fin (n + 1) → C(CI, CI)) (hρ₀ : ∀ i, ρ i 0 = 0) (hρ₁ : ∀ i, ρ i 1 = 1)
    (he : ∀ i t, f (boundaryInclusion (e i t)) = Q.endBoundary i (ρ i t))
    (F : C(CD, M)) (S : ∀ i, C(CI, A (label i))) (hF : F = U.comp f)
    (hS : ∀ i t, (S i t : M) = F (boundaryInclusion (s i t))) :
    cappedFanClass s e A label F S =
      Q.conedClass A label U T +
        ∑ i, capTimeCorrectionClass A (U.comp (Q.endBoundary i)) (ρ i) := by
  let S₀ (i : Fin (n + 1)) : C(CI, Q.sideSet i) :=
    ⟨fun t ↦ ⟨f (boundaryInclusion (s i t)), hside i t⟩,
      (f.continuous.comp (boundaryInclusion.continuous.comp (s i).continuous)).subtype_mk _⟩
  have hQ : ∀ i, MapsTo (TopCat.ofHom U) (Q.sideSet i) (A (label i)) := by
    intro i z hz
    obtain ⟨t, rfl⟩ := hz
    change U (boundaryInclusion (Q.sideArc i t)) ∈ A (label i)
    rw [← hT i t]
    exact (T i t).property
  let push := PolygonClass.map (X := TopCat.of CD) (Y := TopCat.of M)
    Q.sideSet A (TopCat.ofHom U) label hQ
  have hnew : push (cappedFanClass s e Q.sideSet id f S₀) = cappedFanClass s e A label F S := by
    dsimp only [push]
    rw [cappedFanClass_map]
    change cappedFanClass s e A label (U.comp f) _ = _
    rw [← hF]
    apply congrArg (cappedFanClass s e A label F)
    funext i
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    exact (congrArg (fun G : C(CD, M) ↦ G (boundaryInclusion (s i t))) hF).symm.trans
      (hS i t).symm
  have hold : push (Q.conedClass Q.sideSet id (ContinuousMap.id CD) Q.sideParam) =
      Q.conedClass A label U T := by
    dsimp only [push]
    rw [Q.map_conedClass]
    change Q.conedClass A label U _ = Q.conedClass A label U T
    apply congrArg (Q.conedClass A label U)
    funext i
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    exact (hT i t).symm
  have hcorr (i : Fin (n + 1)) : push (capTimeCorrectionClass Q.sideSet (Q.endBoundary i) (ρ i)) =
      capTimeCorrectionClass A (U.comp (Q.endBoundary i)) (ρ i) :=
    capTimeCorrectionClass_map Q.sideSet A (TopCat.ofHom U) label hQ (Q.endBoundary i) (ρ i)
  let old := Q.conedClass Q.sideSet id (ContinuousMap.id CD) Q.sideParam
  let correction (i : Fin (n + 1)) := capTimeCorrectionClass Q.sideSet (Q.endBoundary i) (ρ i)
  have hsource : cappedFanClass s e Q.sideSet id f S₀ = old + ∑ i, correction i :=
    cappedFanClass_source Q s e h₀ h₁ f S₀ (fun _ _ ↦ rfl) ρ hρ₀ hρ₁ he
  have hSum : push (∑ i, correction i) = ∑ i, push (correction i) := map_sum push.hom _ _
  calc
    _ = push (cappedFanClass s e Q.sideSet id f S₀) := hnew.symm
    _ = push (old + ∑ i, correction i) := congrArg
      (fun C : PolygonClass (TopCat.of CD) Q.sideSet ↦ push C) hsource
    _ = push old + push (∑ i, correction i) := map_add push.hom _ _
    _ = Q.conedClass A label U T + ∑ i, push (correction i) := congrArg₂ (· + ·) hold hSum
    _ = _ := congrArg (Q.conedClass A label U T + ·)
      (Finset.sum_congr rfl fun i _ ↦ hcorr i)

/-- Read the expanded end path as the forward input chord or the reversed
output chord, exactly as singular paths. -/
theorem FilledPolygon.oriented_endPath {Q : PolygonExpansion D}
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(CI, M)}
    (u : FilledPolygon Q L chord) (i : Fin (n + 1)) :
    u.map.comp (Q.endBoundary i) = if i = 0 then reverseChord (chord i) else chord i := by
  apply ContinuousMap.ext
  intro t
  change u.map (boundaryInclusion (boundaryArc (Q.beginAngle i) (Q.endAngle i) t)) = _
  rw [u.map_end]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi, reverseChord_apply]
    apply congrArg (chord i)
    exact projIcc_of_mem zero_le_one (unitInterval.symm t).property
  · simp only [ite_eq_right hi]

end JainFirst.Floer
