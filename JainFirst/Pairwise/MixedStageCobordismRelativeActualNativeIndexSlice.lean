module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndex
public import JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice
public import JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionZero

/-!
# The same actual zero-H signed-index comparison with physical slices

For each nonstationary input, the normalized bounded linear slice is
attached to the exact original weighted section whose integer is compared.
There is no assertion of a nonlinear quotient or transversality here.
-/

public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

local instance mixedStageCobordismRelativeActualSignedSliceExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map)
  (G : CobordismFixedBoundaryAmbientFrame (actualInclusion D) v.map)

variable
  (hU₀ : ∀ (s : ChordInterval), u.map (s,chordStart) ∈ range j₀)
  (hU₁ : ∀ (s : ChordInterval), u.map (s,chordFinish) ∈ range j₁)
  (hV₀ : ∀ (s : ChordInterval), v.map (s,chordStart) ∈ range j₀)
  (hV₁ : ∀ (s : ChordInterval), v.map (s,chordFinish) ∈ range j₁)

/-- The two original actual signed sections, each with its exact
nonstationary physical linear slice when the input is nonstationary. -/
@[expose] def MixedStageCobordismRelativeActualIndexSliceConclusion : Prop :=
  ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε →
    ∃ (U : MixedStageCobordismRelativeWeightedSection (j₀ := j₀) (j₁ := j₁) F hU₀ hU₁ δ A)
      (V : MixedStageCobordismRelativeWeightedSection (j₀ := j₀) (j₁ := j₁) G hV₀ hV₁ δ A),
      U.C.sectionMap 0 = 0 ∧ V.C.sectionMap 0 = 0 ∧
      MixedStageCobordismRelativeActualClassIndexReadout D hR profile P rest C u v (U.index - V.index) ∧
        (u.Nonstationary → MixedStageCobordismRelativePhysicalSliceAt D (j₀ := j₀) (j₁ := j₁) u F hU₀ hU₁ U.C) ∧
        (v.Nonstationary → MixedStageCobordismRelativePhysicalSliceAt D (j₀ := j₀) (j₁ := j₁) v G hV₀ hV₁ V.C)

include hj₀ hj₁ hC₀ hC₁

/-- The actual weighted signed-index comparison and the linear index-minus-one
restrictions coexist on precisely the same original full-state sections. -/
theorem exists_mixedStageCobordismRelativeActualNativeIndex_withPhysicalSlices
    (PF : MixedStageCobordismRelativeNativeRoundProfile D F)
    (PG : MixedStageCobordismRelativeNativeRoundProfile D G)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hσ : (nativeForm D).IsNondegenerate)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u.map (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u.map (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range) :
    MixedStageCobordismRelativeActualIndexSliceConclusion D j₀ j₁ hR profile P rest C u v F G hU₀ hU₁ hV₀ hV₁ := by
  unfold MixedStageCobordismRelativeActualIndexSliceConclusion
  obtain ⟨ε,hε,h⟩ := exists_mixedStageCobordismRelativeActualNativeIndex_eq_disc
    D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ u v F G hU₀ hU₁ hV₀ hV₁ PF PG
    hZero hσ hL₀ hL₁ p₀ p₁ hp₀ hp₁ hTrans
  refine ⟨min ε (min PF.rate PG.rate),lt_min hε (lt_min PF.rate_pos PG.rate_pos),fun δ hδ hsmall ↦ ?_⟩
  have hδε := hsmall.trans_le (min_le_left ε (min PF.rate PG.rate))
  have hδr := hsmall.trans_le (min_le_right ε (min PF.rate PG.rate))
  obtain ⟨U,V,hSigned⟩ := h δ hδ hδε
  refine ⟨U,V,mixedStageCobordismRelativeNativeSection_zero U.C,
    mixedStageCobordismRelativeNativeSection_zero V.C,hSigned,?_,?_⟩
  · intro hn
    exact mixedStageCobordismRelativePhysicalSliceAt_of_actualEnd D (j₀ := j₀) (j₁ := j₁) u F hU₀ hU₁ hZero hn U.C U.fredholm
      PF.rate_pos (hδr.trans_le (min_le_left PF.rate PG.rate)) PF.readout PF.matrix
  · intro hn
    exact mixedStageCobordismRelativePhysicalSliceAt_of_actualEnd D (j₀ := j₀) (j₁ := j₁) v G hV₀ hV₁ hZero hn V.C V.fredholm
      PG.rate_pos (hδr.trans_le (min_le_right PF.rate PG.rate)) PG.readout PG.matrix

end JainFirst.Pairwise
