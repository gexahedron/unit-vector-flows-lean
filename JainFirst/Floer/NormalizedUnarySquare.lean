module

public import JainFirst.Floer.SignedSquareClass
public import JainFirst.Floer.NormalizedPolygonClass
public import JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.Cards.ClassInvariant2Comparison
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.PolygonFilling
import all JainFirst.RelativeEvaluation

/-! The normalized unary class equals the signed square class on the
expanded source. Pushforward then gives the exact target class, also when
both horizontal sides have the same global label. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "Square" => ChordInterval × ChordInterval

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {d : PolygonDomain 1} {form : SmoothTwoForm I M} {Q : PolygonData d form}

private theorem sideParam_terminal (P : PolygonExpansion Q) (i : Fin 2) :
    (P.sideParam i 1 : closedDisc) = P.endBoundary i 0 :=
  congrArg boundaryInclusion (P.sideArc_one i)

private theorem sideParam_initial (P : PolygonExpansion Q) (i : Fin 2) :
    (P.sideParam i 0 : closedDisc) = P.endBoundary ((finRotate 2).symm i) 1 :=
  congrArg boundaryInclusion (P.sideArc_zero i)

private theorem reflected_zero : reflectedChordParameter 0 = 1 := by
  apply Subtype.ext
  norm_num [reflectedChordParameter]

private theorem reflected_one : reflectedChordParameter 1 = 0 := by
  apply Subtype.ext
  norm_num [reflectedChordParameter]

/-- The class identity holds already in the cone of the expanded source
with its two actual labelled closed side arcs. No target-space exactness
or homotopy of target maps is needed. -/
theorem PolygonExpansion.normalizedConedClass_eq_signedSquare (P : PolygonExpansion Q)
    (φ : C(Square, closedDisc))
    (hOutput : ∀ t, φ (chordStart, t) = P.endBoundary 0 (reflectedChordParameter t))
    (hInput : ∀ t, φ (chordFinish, t) = P.endBoundary 1 t)
    (hLower : ∀ s, φ (s, chordStart) ∈ P.sideSet 1)
    (hUpper : ∀ s, φ (s, chordFinish) ∈ P.sideSet 0) :
    P.conedClass P.sideSet id (ContinuousMap.id _) P.sideParam -
        outputReversalClass P.sideSet (signedSquareEnd φ 0) =
      signedSquareClass P.sideSet 1 0 φ hLower hUpper := by
  have hrev : reverseChord (signedSquareEnd φ 0) = P.endBoundary 0 := by
    apply ContinuousMap.ext
    intro t
    rw [reverseChord_apply]
    have hs : unitInterval.symm t = reflectedChordParameter t := by
      apply Subtype.ext
      exact unitInterval.coe_symm_eq t
    rw [hs]
    change φ (chordStart, reflectedChordParameter t) = P.endBoundary 0 t
    rw [hOutput, reflectedChordParameter_involutive]
  have hright : signedSquareEnd φ 1 = P.endBoundary 1 := ContinuousMap.ext hInput
  have hLower₀ : signedSquareSide P.sideSet 1 φ 0 hLower 0 = P.sideParam 1 0 := by
    apply Subtype.ext
    change φ (chordStart, chordStart) = _
    rw [hOutput, sideParam_initial, show chordStart = 0 from rfl, reflected_zero,
      show (finRotate 2).symm 1 = 0 by decide]
  have hLower₁ : signedSquareSide P.sideSet 1 φ 0 hLower 1 = P.sideParam 1 1 := by
    apply Subtype.ext
    change φ (chordFinish, chordStart) = _
    rw [hInput, sideParam_terminal, show chordStart = 0 from rfl]
  have hUpper₀ : signedSquareSide P.sideSet 0 φ 1 hUpper 0 = P.sideParam 0 1 := by
    apply Subtype.ext
    change φ (chordStart, chordFinish) = _
    rw [hOutput, sideParam_terminal, show chordFinish = 1 from rfl, reflected_one]
  have hUpper₁ : signedSquareSide P.sideSet 0 φ 1 hUpper 1 = P.sideParam 0 0 := by
    apply Subtype.ext
    change φ (chordFinish, chordFinish) = _
    rw [hInput, sideParam_initial, show (finRotate 2).symm 0 = 1 by decide,
      show chordFinish = 1 from rfl]
  apply polygonClass_boundary_injective_of_contractibleSpace (X := TopCat.of closedDisc) P.sideSet
  rw [map_sub, P.boundary_conedClass _ _ _ _ (fun _ _ ↦ rfl), outputReversalClass_boundary,
    signedSquareClass_boundary, hrev, hright, hLower₀, hLower₁, hUpper₀, hUpper₁]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero,
    id_eq, ContinuousMap.id_comp, ← ContinuousMap.comp_assoc, PolygonExpansion.endBoundary,
    map_add, map_sub]
  abel

variable {P : PolygonExpansion Q} (L : O → Set M) (label : Fin 2 → O)
  {chord : Fin 2 → C(ChordInterval, M)} (u : FilledPolygon P (L ∘ label) chord)

/-- The actual compactified map sends each closed source side into its
specified global Lagrangian. -/
theorem FilledPolygon.map_mem_label_of_mem_sideSet (i : Fin 2) {q : closedDisc}
    (hq : q ∈ P.sideSet i) : u.map q ∈ L (label i) := by
  obtain ⟨t, rfl⟩ := hq
  exact u.map_side i t

/-- For an actual filled unary polygon, the signed square through the
given compact coordinates has its complete normalized integral class. -/
theorem FilledPolygon.normalizedPolygonClassWithLabels_eq_signedSquare
    (φ : C(Square, closedDisc))
    (hOutput : ∀ t, φ (chordStart, t) = P.endBoundary 0 (reflectedChordParameter t))
    (hInput : ∀ t, φ (chordFinish, t) = P.endBoundary 1 t)
    (hLower : ∀ s, φ (s, chordStart) ∈ P.sideSet 1)
    (hUpper : ∀ s, φ (s, chordFinish) ∈ P.sideSet 0) :
    u.normalizedPolygonClassWithLabels L label =
      signedSquareClass L (label 1) (label 0) (u.map.comp φ)
        (fun s ↦ u.map_mem_label_of_mem_sideSet L label 1 (hLower s))
        (fun s ↦ u.map_mem_label_of_mem_sideSet L label 0 (hUpper s)) := by
  let hmap (i : Fin 2) : MapsTo (TopCat.ofHom u.map) (P.sideSet i) (L (label i)) :=
    fun _ hq ↦ u.map_mem_label_of_mem_sideSet L label i hq
  let push := PolygonClass.map P.sideSet L (TopCat.ofHom u.map) label hmap
  have hout : (TopCat.ofHom u.map).hom.comp (signedSquareEnd φ 0) = chord 0 := by
    ext t
    change u.map (φ (chordStart, t)) = chord 0 t
    rw [hOutput, PolygonExpansion.endBoundary, ContinuousMap.comp_apply, u.map_end, ite_eq_left rfl]
    apply congrArg (chord 0)
    rw [show (1 - (reflectedChordParameter t : ℝ)) = (t : ℝ) by
      change 1 - (1 - (t : ℝ)) = (t : ℝ)
      ring]
    exact projIcc_of_mem zero_le_one t.property
  have hraw : push (P.conedClass P.sideSet id (ContinuousMap.id _) P.sideParam) =
      u.polygonClassWithLabels L label := by
    dsimp only [push]
    rw [P.map_conedClass, u.polygonClassWithLabels_eq_conedClass L label]
    rfl
  have h := congrArg (fun B ↦ push.hom B)
    (P.normalizedConedClass_eq_signedSquare φ hOutput hInput hLower hUpper)
  change push (_ - _) = push _ at h
  rw [map_sub, hraw] at h
  change u.polygonClassWithLabels L label -
      PolygonClass.map P.sideSet L (TopCat.ofHom u.map) label hmap
        (outputReversalClass P.sideSet (signedSquareEnd φ 0)) =
      PolygonClass.map P.sideSet L (TopCat.ofHom u.map) label hmap
        (signedSquareClass P.sideSet 1 0 φ hLower hUpper) at h
  rw [outputReversalClass_map, hout, signedSquareClass_map] at h
  exact h

end JainFirst.Floer
