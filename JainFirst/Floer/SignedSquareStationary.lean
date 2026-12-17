module

public import JainFirst.Floer.SignedSquareClass
public import JainFirst.Floer.NormalizedUnarySquare
import JainFirst.Floer.Cards.ClassInvariant2Cone
import TauCeti.Geometry.Convex.ConvexSpace.Defs
import all JainFirst.RelativeEvaluation

/-! A square constant in its longitudinal variable has zero signed
integral class. Its transverse chord can be an arbitrary continuous path. -/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local notation "Square" => ChordInterval × ChordInterval

private def endValue (b : Bool) : ChordInterval := if b then 1 else 0

private def endSide (b : Bool) : Set ChordInterval := {endValue b}

private instance endSide_contractible (b : Bool) : ContractibleSpace (endSide b) := by
  let _ : Nonempty (endSide b) := ⟨⟨endValue b, mem_singleton _⟩⟩
  let _ : Subsingleton (endSide b) :=
    ⟨fun x y ↦ Subtype.ext (x.property.trans y.property.symm)⟩
  infer_instance

private abbrev τ : C(Square, ChordInterval) := ContinuousMap.snd

private theorem lower_trace (s : ChordInterval) : τ (s, 0) ∈ endSide false := mem_singleton _
private theorem upper_trace (s : ChordInterval) : τ (s, 1) ∈ endSide true := mem_singleton _

private theorem transverseProjection_class_zero :
    signedSquareClass endSide false true τ lower_trace upper_trace = 0 := by
  let _ : ContractibleSpace ChordInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  apply polygonClass_boundary_injective_of_contractibleSpace (X := TopCat.of ChordInterval) endSide
  rw [signedSquareClass_boundary,
    (PolygonClass.boundary (X := TopCat.of ChordInterval) endSide).map_zero]
  have hEnd : signedSquareEnd τ 1 = signedSquareEnd τ 0 := by ext t; rfl
  have hlo : signedSquareSide endSide false τ 0 lower_trace 1 =
      signedSquareSide endSide false τ 0 lower_trace 0 := Subtype.ext rfl
  have hhi : signedSquareSide endSide true τ 1 upper_trace 1 =
      signedSquareSide endSide true τ 1 upper_trace 0 := Subtype.ext rfl
  simp only [hEnd, hlo, hhi, sub_self, map_zero, zero_add]

/-- The actual longitudinally stationary square represents zero, even
when its transverse chord is nonconstant and the side labels differ. -/
theorem signedSquareClass_eq_zero_of_stationary {Y O : Type} [TopologicalSpace Y]
    (L : O → Set Y) (a b : O) (F : C(Square, Y))
    (hLower : ∀ s, F (s, 0) ∈ L a) (hUpper : ∀ s, F (s, 1) ∈ L b)
    (γ : C(ChordInterval, Y)) (hF : ∀ s t, F (s, t) = γ t) :
    signedSquareClass L a b F hLower hUpper = 0 := by
  let label : Bool → O := fun i ↦ if i then b else a
  have hMap (i : Bool) : MapsTo (TopCat.ofHom γ) (endSide i) (L (label i)) := by
    intro t ht
    have he : t = endValue i := ht
    subst t
    cases i
    · exact (hF 0 0) ▸ hLower 0
    · exact (hF 0 1) ▸ hUpper 0
  have h := signedSquareClass_map endSide L false true τ lower_trace upper_trace
    (TopCat.ofHom γ) label hMap
  rw [transverseProjection_class_zero, map_zero] at h
  have heq : F = γ.comp τ := ContinuousMap.ext fun q ↦ hF q.1 q.2
  subst F
  exact h.symm

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {d : PolygonDomain 1} {form : SmoothTwoForm I M} {Q : PolygonData d form}
  {P : PolygonExpansion Q} (L : O → Set M) (label : Fin 2 → O)
  {chord : Fin 2 → C(ChordInterval, M)} (u : FilledPolygon P (L ∘ label) chord)

/-- The normalized class of a filled unary stationary main map is zero
under its actual compact square coordinates. The chord itself may vary
in its transverse time. -/
theorem FilledPolygon.normalizedPolygonClassWithLabels_eq_zero_of_stationarySquare
    (φ : C(Square, closedDisc))
    (hOutput : ∀ t, φ (chordStart, t) = P.endBoundary 0 (reflectedChordParameter t))
    (hInput : ∀ t, φ (chordFinish, t) = P.endBoundary 1 t)
    (hLower : ∀ s, φ (s, chordStart) ∈ P.sideSet 1)
    (hUpper : ∀ s, φ (s, chordFinish) ∈ P.sideSet 0)
    (hStationary : ∀ s t, u.map (φ (s, t)) = chord 0 t) :
    u.normalizedPolygonClassWithLabels L label = 0 := by
  rw [u.normalizedPolygonClassWithLabels_eq_signedSquare L label φ hOutput hInput hLower hUpper]
  exact signedSquareClass_eq_zero_of_stationary L (label 1) (label 0)
    (u.map.comp φ) _ _ (chord 0) hStationary

end JainFirst.Floer
