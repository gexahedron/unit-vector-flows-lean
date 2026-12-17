module

public import JainFirst.Floer.NormalizedActualUnaryStripClass
public import JainFirst.NativeInterface.V2.Milestones
import all JainFirst.NativeInterface.V2.Milestones
import all JainFirst.Floer.SignedSquareClass
import all JainFirst.Floer.PolygonFilling

/-! The normalized filled class agrees with the signed class of the
same actual native strip, with the original global boundary labels. -/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)
  (a b : O) {input output : D.Generators a b}

/-- The signed square of an actual native strip is the literal global class. -/
theorem signedSquareClass_eq_stripClassWithLabels (v : Strip input output) :
    Floer.signedSquareClass L a b v.map v.atLower v.atUpper = stripClassWithLabels D a b v := by
  unfold Floer.signedSquareClass stripClassWithLabels Floer.signedSquareSide
  rfl

/-- For identical physical maps through the actual expanded chart, the normalized
filled polygon and the actual native strip have literally equal open classes. -/
theorem normalizedActualUnaryClass_eq_stripClassWithLabels
    (d : PolygonDomain 1) {chord : Fin 2 → C(ChordInterval,M)}
    (u : FilledPolygon (explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d))
      (L ∘ ![b,a]) chord) (v : Strip input output)
    (hv : v.map = u.map.comp (UnaryStrip.expandedUnaryStripSlice d)) :
    u.normalizedPolygonClassWithLabels L ![b,a] = stripClassWithLabels D a b v := by
  let q := UnaryStrip.expandedUnaryStripSlice d
  let F := u.map.comp q
  have hL (s : ChordInterval) : F (s, chordStart) ∈ L a :=
    u.map_mem_label_of_mem_sideSet L ![b,a] 1
      (UnaryStrip.expandedUnaryStripSlice_sides (D.pairData a b) d s).1
  have hU (s : ChordInterval) : F (s, chordFinish) ∈ L b :=
    u.map_mem_label_of_mem_sideSet L ![b,a] 0
      (UnaryStrip.expandedUnaryStripSlice_sides (D.pairData a b) d s).2
  have hClass : u.normalizedPolygonClassWithLabels L ![b,a] =
      signedSquareClass L a b F hL hU :=
    UnaryStrip.normalizedActualUnaryClass_eq_signedSquare (D.pairData a b) d L ![b,a] u
  have hCong (f : C(ChordInterval × ChordInterval, M)) (hf : f = F)
      (h₀ : ∀ s, f (s, chordStart) ∈ L a) (h₁ : ∀ s, f (s, chordFinish) ∈ L b) :
      signedSquareClass L a b f h₀ h₁ = signedSquareClass L a b F hL hU := by
    subst f
    rfl
  exact hClass.trans ((hCong v.map hv v.atLower v.atUpper).symm.trans
    (signedSquareClass_eq_stripClassWithLabels D a b v))

end JainFirst.NativeInterface.V2
