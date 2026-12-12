module

public import JainFirst.Pairwise.NativeSelectedMovingEndpointDirectional
public import JainFirst.Native.StripAnalysis.StripDirectionalUniformRightInverse
import Mathlib.Topology.Order.Compact

/-!
# A uniform directional right-inverse bound for one original moving endpoint

The original moving datum, selection, physical strip, certified section,
weight and trace planes remain fixed. The bound is chosen after that
section and before every slope in its full original closed interval.
The existing Moving5 theorem supplies all pointwise Fredholm/right-inverse
facts; compactness supplies the missing common norm bound.

This is not uniformity over different strips, sections, windows or data,
and does not provide cut, kernel, phase or full gluing estimates.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedMovingEndpointUniformRightInverse

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis
open GraphTrace NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeCylindricalReindex CylindricalGraphBraneAttachment
  NativeCylindricalCommonWeightPicker NativeCylindricalSelectedAllStripRegularity
  NativeCylindricalSelectedComparison NativeSelectedContinuationRegularity
  NativeSelectedCylindricalDirectionalWitness NativeSelectedMovingEndpointBranes
  NativeSelectedMovingEndpointDirectional
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers Unconditional.CylindricalRegularity.Aligned

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Package compactness before specializing the family to the large moving
endpoint context. The pointwise proposition is retained without unfolding it. -/
private theorem uniform_rightInverse_preserving_property
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (δ : ℝ) (D : ℝ → X →L[ℝ] Y) (hD : Continuous D)
    (property : ℝ → Prop)
    (hPointwise : ∀ α : ℝ, |α| ≤ δ →
      property α ∧ ∃ Q : Y →L[ℝ] X,
        (D α).comp Q = ContinuousLinearMap.id ℝ Y) :
    ∃ M > (0 : ℝ), ∀ α : ℝ, |α| ≤ δ →
      property α ∧ ∃ Q : Y →L[ℝ] X,
        (D α).comp Q = ContinuousLinearMap.id ℝ Y ∧ ‖Q‖ ≤ M := by
  obtain ⟨M, hM, hBound⟩ :=
    JainFirst.Analysis.exists_uniform_rightInverse_on_compact
      (Icc (-δ) δ) isCompact_Icc D hD
      (fun α hα ↦ (hPointwise α (abs_le.mpr hα)).2)
  exact ⟨M, hM, fun α hα ↦
    ⟨(hPointwise α hα).1, hBound α (abs_le.mp hα)⟩⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "RD" => RemainingDart edge
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef Up hUp a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The raw-jet completion uses its existing submodule normed-space structure. -/
local instance (planes : Bool → ℝ → Submodule ℝ Fibre) :
    NormedSpace ℝ (StripW1p 0 planes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p 0 planes 4)

/-- The same original Moving5 inputs give one right-inverse norm bound
for all slopes in the original closed interval. No new inverse or bound
premise is introduced, and no original choice is replaced. -/
theorem movingEndpoint_originalSection_directional_uniform_rightInverse
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    {ordinaryAxes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (bEnd : HilbertParameters) (S : RetainedSelectionWindows hQ W bEnd δ)
    (s : Finset E) (he : edge ∉ s) (bCyl : HilbertParameters)
    (hRegular : SelectedStageParameterRegular hQ W S s bCyl)
    (forward positive : Bool)
    {input output : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (movingLowerTrack G edge hRef Up hUp
        (NativeCylindricalAdmissible.bufferedWindow W) a forward
        (movingEndpoint positive))
      (upperBrane edge hR s).support}
    (u : Strip (retainedData hQ W bEnd s bCyl) input output) :
    let outgoing := movingEndpointOutgoing forward positive
    let v := selectedMovingEndpointStrip hQ W bEnd s bCyl forward positive u
    let j₀ := lowerEmbedding G φ edge P₀ (contDiff_selectedEndpointProfile W outgoing)
    let j₁ := upperEmbedding edge hR s
    let h₀ := Unconditional.CrossBlock.lower_mem_range RD j₀
      (lowerEmbedding_range G φ edge P₀ (contDiff_selectedEndpointProfile W outgoing)) v
    let h₁ := Unconditional.CrossBlock.upper_mem_range RD j₁
      (upperEmbedding_range edge hR s) v
    let K := Unconditional.CrossBlock.family RD j₀ j₁
      (lowerEmbedding_range G φ edge P₀ (contDiff_selectedEndpointProfile W outgoing))
      (upperEmbedding_range edge hR s)
      (selectedEndpointSelection hQ W S s he bCyl outgoing) v
    ∀ (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W bEnd s bCyl)
        K.tube δ (cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁)),
      MixedStageCobordismRelativeUniformWeightCertificate RD j₀ j₁ v
        K.frame h₀ h₁ K.reference C →
      Surjective C.linearization ∧
      ∃ M > (0 : ℝ), ∀ α : ℝ, |α| ≤ δ →
        (stripJetOperator 0
          (cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁) 4
          (stripDirectionalSymbol C.centreSymbol α)).IsFredholm ∧
        ∃ rightInverse : StripLp (E := Fibre) 4 →L[ℝ]
            StripW1p 0
              (cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁) 4,
          (stripJetOperator 0
            (cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁) 4
            (stripDirectionalSymbol C.centreSymbol α)).comp rightInverse =
              ContinuousLinearMap.id ℝ _ ∧ ‖rightInverse‖ ≤ M := by
  intro outgoing v j₀ j₁ h₀ h₁ K C hC
  let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  let planes : Bool → ℝ → Submodule ℝ Fibre :=
    cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁
  let D : ℝ → StripW1p 0 planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
    fun α ↦ stripJetOperator 0 planes 4 (stripDirectionalSymbol C.centreSymbol α)
  have hOriginal := movingEndpoint_originalSection_directional
    (V := V) (E := E) (G := G) (φ := φ) (edge := edge)
    (R := R) (hR := hR) (a := a) (U := U) (Q := Q)
    hQ W (ordinaryAxes := ordinaryAxes) (ε := ε) (F := F)
    (aL := aL) (δ := δ) hWeight bEnd S s he bCyl
    hRegular forward positive (input := input) (output := output) u C hC
  refine ⟨hOriginal.1, ?_⟩
  exact uniform_rightInverse_preserving_property
    (X := StripW1p 0 planes 4) (Y := StripLp (E := Fibre) 4)
    δ D (continuous_stripJetOperator_directional_slope (E := Fibre) planes 4 C.centreSymbol)
    (fun α ↦ (D α).IsFredholm) hOriginal.2

end JainFirst.Pairwise.NativeSelectedMovingEndpointUniformRightInverse
