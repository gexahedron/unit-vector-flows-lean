module

public import JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes
public import JainFirst.Pairwise.MixedStageCobordismRelativeFramedLoop
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding
import all JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore

/-! The same signed fixed-label class for literal inverse-gauged
continuation centres. Full coincident end paths suffice; neither raw end
path is required to be constant in the planar coordinate. -/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "Core" => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" => mixedStageCobordismRelativeReference D

variable {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))

local notation "Lower" => cobordismFixedBoundaryLower profile P
local notation "Upper" => cobordismFixedBoundaryUpper hR rest
local notation "Labels" => stripLabels Lower Upper

variable
  (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P)) (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)), C.plane false ⟨j₀ x, hx⟩ =
    mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)), C.plane true ⟨j₁ x, hx⟩ =
    mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  (u v : C(Square, Xₘ D))
  (hu₀ : ∀ s, u (s, chordStart) ∈ (cobordismFixedBoundaryLower profile P))
  (hu₁ : ∀ s, u (s, chordFinish) ∈ (cobordismFixedBoundaryUpper hR rest))
  (hv₀ : ∀ s, v (s, chordStart) ∈ (cobordismFixedBoundaryLower profile P))
  (hv₁ : ∀ s, v (s, chordFinish) ∈ (cobordismFixedBoundaryUpper hR rest))
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
  (G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) v)
  (e f : (Rₘ D) ≃L[ℝ] (Fₘ D))
  (he : mixedStageCobordismRelativeRoundReadout D F e)
  (hf : mixedStageCobordismRelativeRoundReadout D G f)

local notation "Φ" => mixedStageCobordismRelativeComplexFrame D F e he
local notation "Ψ" => mixedStageCobordismRelativeComplexFrame D G f hf
local notation "u₀" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ u (s, chordStart) ∈ S) (hj₀)) (hu₀ s))
local notation "u₁" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ u (s, chordFinish) ∈ S) (hj₁)) (hu₁ s))
local notation "v₀" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ v (s, chordStart) ∈ S) (hj₀)) (hv₀ s))
local notation "v₁" => (fun s ↦ Eq.mpr
  (congrArg (fun S ↦ v (s, chordFinish) ∈ S) (hj₁)) (hv₁ s))

include he hf hC₀ hC₁ in
/-- The measured physical round-readout frames determine a continuous
based loop, with the original signed native integer. Every choice of
real bases for the actual four trace planes reads this same loop. -/
theorem exists_originalCollaredFixedLabelRelativeLoop
    (hUVface : ∀ (d : Bool) t, u (edge d, t) = v (edge d, t))
    (hΦend : ∀ (d : Bool) t, (Φ) (edge d, t) = (Φ) (edge d, mid))
    (hΨend : ∀ (d : Bool) t, (Ψ) (edge d, t) = (Ψ) (edge d, mid)) :
    ∃ Γ : Path (1 : Circle) 1,
      C.maslov (closedSignedSquareDifference (X := TopCat.of (Xₘ D)) (Labels) false true u v
        hu₀ hu₁ hv₀ hv₁ (hUVface false) (hUVface true)) = Circle.degree Γ ∧
      ∀ (s : ℝ) (A B : Bool → (Fₘ D) ≃L[ℂ] (Fₘ D)),
        (∀ b, (Ref).map ((A b).toLinearMap.restrictScalars ℝ) =
          (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame u₀ u₁ b s).map e.toLinearMap) →
        (∀ b, (Ref).map ((B b).toLinearMap.restrictScalars ℝ) =
          (cobordismFixedBoundaryTracePlanes j₀ j₁ v G.frame v₀ v₁ b s).map f.toLinearMap) →
        Γ (stripParameter s) = relativeComplexFramePhase (fun b _ ↦ A b) (fun b _ ↦ B b) (stripParameter s) := by
  have hΦ := continuous_mixedStageCobordismRelativeComplexFrame D F e he
  have hΨ := continuous_mixedStageCobordismRelativeComplexFrame D G f hf
  have hUL (b : Bool) (s : ChordInterval) : u (s, edge b) ∈ (Labels) b := by
    cases b
    · exact hu₀ s
    · exact hu₁ s
  have hVL (b : Bool) (s : ChordInterval) : v (s, edge b) ∈ (Labels) b := by
    cases b
    · exact hv₀ s
    · exact hv₁ s
  let sec : Bool → ∀ p : (Xₘ D), (DetCore).Fiber p := fun b p ↦ C.value b p
  have hsec : ∀ b, Continuous (fun p ↦ (⟨p, sec b p⟩ : (DetCore).TotalSpace)) := C.continuous_value
  have hn : ∀ b (p : (Labels) b), sec b p.val ≠ 0 := C.ne_zero
  have hray : ∀ b (p : (Labels) b), sec b p.val ∈
      determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D) (C.realForm b p) := C.ray
  obtain ⟨Γ,hDeg,hLoop⟩ := exists_mixedStageCobordismRelativeFramedLoop D
    (X := TopCat.of (Xₘ D)) (Core) (Labels) sec hsec hn C.plane C.realForm
    (mixedStageCobordismRelativeReference_isRealForm D) hray
    u v hUL hVL hUVface (Φ) (Ψ) hΦ hΨ hΦend hΨend
  refine ⟨Γ, ?_, ?_⟩
  · unfold MixedStageCobordismRelativeSections.maslov
    exact hDeg
  · intro s A B hA hB
    apply hLoop (stripParameter s) A B
    · intro b
      rw [hA]
      exact mixedStageCobordismRelativeComplexFrame_map_tracePlane D F e he j₀ j₁ C hC₀ hC₁
        hu₀ hu₁ u₀ u₁ b s
    · intro b
      rw [hB]
      exact mixedStageCobordismRelativeComplexFrame_map_tracePlane D G f hf j₀ j₁ C hC₀ hC₁
        hv₀ hv₁ v₀ v₁ b s

/-- info: 'JainFirst.Pairwise.exists_originalCollaredFixedLabelRelativeLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_originalCollaredFixedLabelRelativeLoop

end JainFirst.Pairwise

