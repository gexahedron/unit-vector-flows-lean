module

public import JainFirst.Pairwise.NativeSelectedCylindricalOriginalDirectional
public import JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
public import JainFirst.Unconditional.CrossBlock.Interface

/-!
# Directional operators on the original selected cylindrical section

The existing all-strip regularity predicate may supply a weighted section
different from a separately retained section on the SAME selected family.
Their full original weight certificates identify both centre symbols with
the family's one reference symbol. Thus onto transfers to the supplied
original section without replacing that section or either chart record.

The original packet supplies the actual identity-flow endpoint spectra for
both permitted profiles. The outgoing and incoming callers below use the
two components of the actual SelectedStageParameterRegular witness, at
the original parameters and weight. No new cap or member is selected.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis
open GraphTrace NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeCylindricalReindex CylindricalGraphBraneAttachment
  NativeCylindricalCommonWeightPicker NativeCylindricalSelectedAllStripRegularity
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers Unconditional.CylindricalRegularity.Aligned

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The regularity witness and the supplied original section have the same
actual raw symbol because both retain the same family reference. The
directional conclusion is about the supplied C, not a replacement chart. -/
theorem originalSection_directional_of_retainedLevelRegular
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    {ordinaryAxes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (s : Finset E) (bEnd bCyl : HilbertParameters)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (hProfile : profile = (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile ∨
      (profile = (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile ∧ edge ∉ s))
    {r η : ℝ}
    (selection : RetainedMemberSelection hQ W hprofile bEnd s bCyl r η)
    {input output : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W bEnd s bCyl) input output)
    (hRegular : RetainedLevelRegular hQ W hprofile bEnd s bCyl selection δ u) :
    let j₀ := lowerEmbedding G φ edge P₀ hprofile
    let j₁ := upperEmbedding edge hR s
    let h₀ := Unconditional.CrossBlock.lower_mem_range RD j₀
      (lowerEmbedding_range G φ edge P₀ hprofile) u
    let h₁ := Unconditional.CrossBlock.upper_mem_range RD j₁
      (upperEmbedding_range edge hR s) u
    let K := Unconditional.CrossBlock.family RD j₀ j₁
      (lowerEmbedding_range G φ edge P₀ hprofile)
      (upperEmbedding_range edge hR s) selection u
    ∀ (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W bEnd s bCyl)
        K.tube δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁)),
      MixedStageCobordismRelativeUniformWeightCertificate RD j₀ j₁ u
        K.frame h₀ h₁ K.reference C →
      Surjective C.linearization ∧
      ∀ α : ℝ, |α| ≤ δ →
        (stripJetOperator 0
          (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4
          (stripDirectionalSymbol C.centreSymbol α)).IsFredholm ∧
        ∃ rightInverse : StripLp (E := Fibre) 4 →L[ℝ]
            StripW1p 0
              (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4,
          (stripJetOperator 0
            (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4
            (stripDirectionalSymbol C.centreSymbol α)).comp rightInverse =
              ContinuousLinearMap.id ℝ _ := by
  intro j₀ j₁ h₀ h₁ K C hC
  obtain ⟨C', hC', hOnto'⟩ := hRegular
  have hSymbol : C.centreSymbol = C'.centreSymbol :=
    hC.sameSymbol.trans hC'.sameSymbol.symm
  have hOperator : C.linearization = C'.linearization := by
    rw [C.linearization_eq_centreSymbol, C'.linearization_eq_centreSymbol, hSymbol]
  have hOnto : Surjective C.linearization := by
    rw [hOperator]
    exact hOnto'
  exact ⟨hOnto, selected_cylindrical_originalDirectional_rightInverse
    hQ W hWeight s bEnd bCyl hprofile hProfile u K C hOnto⟩

/-- The actual outgoing component of the original stage-parameter
regularity witness yields directional operators on every supplied section
with that same retained family certificate. -/
theorem outgoing_originalSection_directional
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    {ordinaryAxes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (bEnd : HilbertParameters) (S : RetainedSelectionWindows hQ W bEnd δ)
    (s : Finset E) (bCyl : HilbertParameters)
    (hRegular : SelectedStageParameterRegular hQ W S s bCyl)
    {input output : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (L₀ (cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H ((NativeCylindricalAdmissible.bufferedWindow W).C + 1))) (L₁ s)}
    (u : Strip (retainedData hQ W bEnd s bCyl) input output) :
    let j₀ := lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H ((NativeCylindricalAdmissible.bufferedWindow W).C + 1))
    let j₁ := upperEmbedding edge hR s
    let h₀ := Unconditional.CrossBlock.lower_mem_range RD j₀
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H ((NativeCylindricalAdmissible.bufferedWindow W).C + 1))) u
    let h₁ := Unconditional.CrossBlock.upper_mem_range RD j₁
      (upperEmbedding_range edge hR s) u
    let K := Unconditional.CrossBlock.family RD j₀ j₁
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)))
      (upperEmbedding_range edge hR s) (S.outSelect s bCyl) u
    ∀ (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W bEnd s bCyl)
        K.tube δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁)),
      MixedStageCobordismRelativeUniformWeightCertificate RD j₀ j₁ u
        K.frame h₀ h₁ K.reference C →
      Surjective C.linearization ∧
      ∀ α : ℝ, |α| ≤ δ →
        (stripJetOperator 0
          (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4
          (stripDirectionalSymbol C.centreSymbol α)).IsFredholm ∧
        ∃ rightInverse : StripLp (E := Fibre) 4 →L[ℝ]
            StripW1p 0
              (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4,
          (stripJetOperator 0
            (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4
            (stripDirectionalSymbol C.centreSymbol α)).comp rightInverse =
              ContinuousLinearMap.id ℝ _ := by
  exact originalSection_directional_of_retainedLevelRegular hQ W hWeight s bEnd bCyl
    (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H ((NativeCylindricalAdmissible.bufferedWindow W).C + 1))
    (Or.inl rfl) (S.outSelect s bCyl) u (hRegular.1.2.2 u)

/-- The actual incoming component of the original stage-parameter
regularity witness yields directional operators on every supplied section
with that same retained family certificate. -/
theorem incoming_originalSection_directional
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
    {input output : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (L₀ (cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2))) (L₁ s)}
    (u : Strip (retainedData hQ W bEnd s bCyl) input output) :
    let j₀ := lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2))
    let j₁ := upperEmbedding edge hR s
    let h₀ := Unconditional.CrossBlock.lower_mem_range RD j₀
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2))) u
    let h₁ := Unconditional.CrossBlock.upper_mem_range RD j₁
      (upperEmbedding_range edge hR s) u
    let K := Unconditional.CrossBlock.family RD j₀ j₁
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)))
      (upperEmbedding_range edge hR s) (S.inSelect s he bCyl) u
    ∀ (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W bEnd s bCyl)
        K.tube δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁)),
      MixedStageCobordismRelativeUniformWeightCertificate RD j₀ j₁ u
        K.frame h₀ h₁ K.reference C →
      Surjective C.linearization ∧
      ∀ α : ℝ, |α| ≤ δ →
        (stripJetOperator 0
          (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4
          (stripDirectionalSymbol C.centreSymbol α)).IsFredholm ∧
        ∃ rightInverse : StripLp (E := Fibre) 4 →L[ℝ]
            StripW1p 0
              (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4,
          (stripJetOperator 0
            (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁) 4
            (stripDirectionalSymbol C.centreSymbol α)).comp rightInverse =
              ContinuousLinearMap.id ℝ _ := by
  exact originalSection_directional_of_retainedLevelRegular hQ W hWeight s bEnd bCyl
    (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow W).H (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2))
    (Or.inr ⟨rfl, he⟩) (S.inSelect s he bCyl) u ((hRegular.2 he).2.2 u)

end JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness
