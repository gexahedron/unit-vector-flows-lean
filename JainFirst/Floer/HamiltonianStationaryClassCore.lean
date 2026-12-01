module

public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.StripPrismNativeCore
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.SplitProductStripsCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripPrismNativeCore
import all JainFirst.StripPrismSubdivisionCore
import all JainFirst.RelativeEvaluationCore

/-! A stationary Hamiltonian strip contributes zero in the full integral labelled
class group. This proves the inactive product factor has unit character weight,
including when its chord is nonconstant in time. -/

public noncomputable section

open CategoryTheory Convexity Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[instance_reducible] private def stationaryConvexSpace
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : ConvexSpace ℝ V := .ofModule

attribute [local instance] stationaryConvexSpace

private theorem affineTriangle_eq_of_same_second {M : Type} [TopologicalSpace M]
    (f : C(ℝ × ℝ, M)) (hf : ∀ a b, a.2 = b.2 → f a = f b)
    (v w : Fin 3 → ℝ × ℝ) (hw : ∀ i, (v i).2 = (w i).2) :
    StripPrism.affineChain f v = StripPrism.affineChain f w := by
  unfold StripPrism.affineChain
  congr 1
  apply ContinuousMap.ext
  intro z
  change f (StdSimplex.affineMapMk v z) = f (StdSimplex.affineMapMk w z)
  apply hf
  simp [StdSimplex.affineMapMk_apply_eq_sum_of_fintype, Fin.sum_univ_three, hw]

private theorem stationary_affineChain_eq_of_constant
    {V M : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    (f : C(V, M)) (p : M) (hf : ∀ x, f x = p) {n : ℕ}
    (v w : Fin (n + 1) → V) : StripPrism.affineChain f v = StripPrism.affineChain f w := by
  unfold StripPrism.affineChain
  congr 1
  apply ContinuousMap.ext
  intro x
  exact (hf _).trans (hf _).symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- A genuine stationary strip has zero full labelled class; neither its area
nor a quotient of the class group is used to infer this. -/
theorem stationaryStrip_polygonClass_zero (u : Strip D input output)
    (hu : SplitProduct.StationaryStrip D u) : u.polygonClass = 0 := by
  have hf (a b : ℝ × ℝ) (hab : a.2 = b.2) : u.prismMap a = u.prismMap b := by
    change u.map (chordParameter a.1, chordParameter a.2) =
      u.map (chordParameter b.1, chordParameter b.2)
    rw [hu, hu, hab]
  have hr : StripPrism.rectangleClass (stripLabels L₀ L₁)
      u.prismMap u.prismSides 0 1 =
    StripPrism.rectangleClass (stripLabels L₀ L₁) u.prismMap u.prismSides 0 0 := by
    unfold StripPrism.rectangleClass
    apply congrArg₂ (PolygonClass.ofChains _)
    · unfold StripPrism.rectangleChain
      apply congrArg₂ (· - ·)
      · exact affineTriangle_eq_of_same_second u.prismMap hf _ _ (fun i ↦ by fin_cases i <;> rfl)
      · exact affineTriangle_eq_of_same_second u.prismMap hf _ _ (fun i ↦ by fin_cases i <;> rfl)
    · unfold StripPrism.rectangleSides
      apply congrArg₂ (· - ·)
      · apply congrArg (PolygonClass.side _ false 1)
        exact stationary_affineChain_eq_of_constant (u.prismSides false)
          ⟨input.val chordStart, input.property.1⟩
          (fun s ↦ Subtype.ext (hu (chordParameter s, chordStart))) _ _
      · apply congrArg (PolygonClass.side _ true 1)
        exact stationary_affineChain_eq_of_constant (u.prismSides true)
          ⟨input.val chordFinish, input.property.2.1⟩
          (fun s ↦ Subtype.ext (hu (chordParameter s, chordFinish))) _ _
  rw [u.polygonClass_eq_rectangleClass, hr]
  have h := StripPrism.rectangleClass_cut (stripLabels L₀ L₁) u.prismMap u.prismSides
    u.prismMap_bottom u.prismMap_top 0 0 0
  have hs := congrArg
    (fun x ↦ x - StripPrism.rectangleClass (stripLabels L₀ L₁) u.prismMap u.prismSides 0 0) h
  simpa only [sub_self, add_sub_cancel_right] using hs.symm

/-- The constructed inactive strip has zero actual integral class. -/
theorem chordStationaryStrip_polygonClass_zero (x : HamiltonianChord D L₀ L₁) :
    (chordStationaryStrip D x).polygonClass = 0 :=
  stationaryStrip_polygonClass_zero _ (chordStationaryStrip_stationary D x)

end JainFirst.Floer
