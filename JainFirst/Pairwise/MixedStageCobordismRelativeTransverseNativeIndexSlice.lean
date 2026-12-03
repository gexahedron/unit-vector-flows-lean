module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice
public import JainFirst.Pairwise.MixedStageCobordismRelativeActualEndReadout
public import JainFirst.Pairwise.NativeCylindricalTraceArea

/-!
# The actual fixed-boundary relative index at real transverse zero-H ends

From the actual pair and transversality at the two original common chords,
construct the genuine physical end profiles, the common-form centre frames,
and the original weighted nonlinear sections. The two indices differ by
the determinant Maslov of their actual signed class and by the two
ordinary relative Maslov contributions. No frame, readout, rate, or
Fredholm assertion is supplied as a premise.
-/

public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 190000

variable (D : Type) [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic (sphereProductForm_isSymplectic D))

local instance mixedStageCobordismRelativeTransverseSliceExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))


variable (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P)) (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)), C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)), C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {A : StripData (nativeForm D)}
  {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)}
  (u v : Strip A input output)

include hj₀ hj₁ hC₀ hC₁

/-- The selected literal fixed-boundary zero-H strip pair admits actual
weighted derivatives with the full signed relative integer and the two
actual native ordinary disc contributions, with physical index-minus-one slices at each nonstationary input. -/
theorem exists_mixedStageCobordismRelativeTransverseNativeIndex_withPhysicalSlices
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u.map (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u.map (side b,mid))
    (hTrans : ∀ b, IsCompl (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range) :
    ∃ (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map)
      (G : CobordismFixedBoundaryAmbientFrame (actualInclusion D) v.map),
    ∃ (hU₀ : ∀ (s : ChordInterval), u.map (s,chordStart) ∈ range j₀)
      (hU₁ : ∀ (s : ChordInterval), u.map (s,chordFinish) ∈ range j₁)
      (hV₀ : ∀ (s : ChordInterval), v.map (s,chordStart) ∈ range j₀)
      (hV₁ : ∀ (s : ChordInterval), v.map (s,chordFinish) ∈ range j₁),
    MixedStageCobordismRelativeActualIndexSliceConclusion D j₀ j₁ hR profile P rest C u v F G
      hU₀ hU₁ hV₀ hV₁ := by
  have hMeet (d : Bool) : u.map (side d,mid) = v.map (side d,mid) := by
    cases d
    · exact (u.atOutput mid).trans (v.atOutput mid).symm
    · exact (u.atInput mid).trans (v.atInput mid).symm
  obtain ⟨r₀,F,e,hr₀,hReadF,hF,he,hCommonF⟩ :=
    exists_mixedStageCobordismRelativeActualEndFrame D j₀ j₁ hj₀ hj₁ u hZero (hω D) hL₀ hL₁ p₀ p₁ hp₀ hp₁ hTrans
  obtain ⟨r₁,G,f,hr₁,hReadG,hG,hf,hCommonG⟩ :=
    exists_mixedStageCobordismRelativeActualEndFrame D j₀ j₁ hj₀ hj₁ v hZero (hω D) hL₀ hL₁ p₀ p₁
      (fun d ↦ (hp₀ d).trans (hMeet d)) (fun d ↦ (hp₁ d).trans (hMeet d)) hTrans
  have hU₀ (s : ChordInterval) : u.map (s,chordStart) ∈ range j₀ :=
    @mixedStageCobordismRelative_mem_range_of_eq N₀ (Xₘ D) (j₀ : N₀ → (Xₘ D)) (cobordismFixedBoundaryLower profile P) hj₀
      (u.map (s,chordStart)) (u.atLower s)
  have hU₁ (s : ChordInterval) : u.map (s,chordFinish) ∈ range j₁ :=
    @mixedStageCobordismRelative_mem_range_of_eq N₁ (Xₘ D) (j₁ : N₁ → (Xₘ D)) (cobordismFixedBoundaryUpper hR rest) hj₁
      (u.map (s,chordFinish)) (u.atUpper s)
  have hV₀ (s : ChordInterval) : v.map (s,chordStart) ∈ range j₀ :=
    @mixedStageCobordismRelative_mem_range_of_eq N₀ (Xₘ D) (j₀ : N₀ → (Xₘ D)) (cobordismFixedBoundaryLower profile P) hj₀
      (v.map (s,chordStart)) (v.atLower s)
  have hV₁ (s : ChordInterval) : v.map (s,chordFinish) ∈ range j₁ :=
    @mixedStageCobordismRelative_mem_range_of_eq N₁ (Xₘ D) (j₁ : N₁ → (Xₘ D)) (cobordismFixedBoundaryUpper hR rest) hj₁
      (v.map (s,chordFinish)) (v.atUpper s)
  let PF : MixedStageCobordismRelativeNativeRoundProfile D F :=
    ⟨r₀,e,hr₀,hReadF,hF,he,hCommonF⟩
  let PG : MixedStageCobordismRelativeNativeRoundProfile D G :=
    ⟨r₁,f,hr₁,hReadG,hG,hf,hCommonG⟩
  refine ⟨F,G,hU₀,hU₁,hV₀,hV₁,?_⟩
  exact exists_mixedStageCobordismRelativeActualNativeIndex_withPhysicalSlices D j₀ j₁ hR profile P rest
    hj₀ hj₁ C hC₀ hC₁ u v F G hU₀ hU₁ hV₀ hV₁ PF PG hZero (hω D).isNondegenerate hL₀ hL₁ p₀ p₁ hp₀ hp₁ (fun b ↦ (hTrans b).disjoint)

end JainFirst.Pairwise
