module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
import all JainFirst.Unconditional.ContinuationEndJets.Interfaces
import all JainFirst.NativeInterface.V2.Strips

/-! Exact two-way compact ordinary/cylindrical continuation for an incoming
cylindrical end. This is the same geometric fixed pair: the incoming compact
upper embedding is literally the ordinary stage brane, even when the two
collar Hamiltonians differ. Chord membership casts do not change either
full path, actual strip, coefficient, family, parameter, or weight. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open Unconditional.OrdinaryStage GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (aC : Dart E → Vec3)
  {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {δ : ℝ}
  (hOrd : ∀ P : OrdinaryStageFamily G φ a F aL, OrdinaryStageAllStagesAdmissible G φ P δ)
  (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR aC δ)
  (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" => nativeTraceEndStageBrane hR small edge (s,false)
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "A" => P.data s
local notation "B" => originalHeightData hRef upper hUpper aC (s,false)

theorem compactIncoming_support_eq : (Y).support = edgeStage s := by
  rw [NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane,
    nativeStageBrane_support]

def ordinaryChord_asCompactIncoming {D₀ : StripData (sphereProductForm (Dart E))}
    (g : mixedStageChord G D₀ s) : HamiltonianChord D₀ G.vertexConstraint (Y).support :=
  ⟨g.val, g.property.1, (compactIncoming_support_eq edge hR s).symm ▸ g.property.2.1, g.property.2.2⟩

omit [DecidableEq E] in
/-- Changing only a proof of chord membership and the equal brane
presentation leaves the full spectral certificate unchanged. -/
private theorem compactIncoming_spectral_of_sameChord
    {P₀ : StripData (sphereProductForm (Dart E))}
    {K₀ K₁ K₀' K₁' : Set (Dart E → UnitSphere)}
    {g : HamiltonianChord P₀ K₀ K₁} {g' : HamiltonianChord P₀ K₀' K₁'}
    {lo hi hi' : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    {gap : ℝ} (hMap : g.val = g'.val) (hHi : hi = hi')
    (hSpec : EndSpectralRealization P₀ lo hi (chordFlow P₀ 0) g gap) :
    EndSpectralRealization P₀ lo hi' (chordFlow P₀ 0) g' gap := by
  unfold EndSpectralRealization at hSpec ⊢
  rw [← hMap, ← hHi]
  exact hSpec

include hOrd hCyl

theorem exists_retainedOrdinaryToIncomingPhysicalFredholm
    (K : CompactContinuationFamily A B) (b : HilbertParameters)
    {input : nativeTraceEndFamilyChord G hR small edge B (s,false)}
    {output : mixedStageChord G A s}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val) :
    FixedPairFredholmWitness X Y K.family b δ u.map input.val output.val := by
  have hTrack := compactIncoming_support_eq edge hR s
  obtain ⟨_,hWeightPlus,hSpecPlus,_⟩ := (hCyl.2 (s,false)).2.2.1 input
  obtain ⟨gapMinus,hWeightMinus,hSpecMinus⟩ := ordinaryCompactSpectra_at_retainedWeight G φ P (hOrd P) s
    (ordinaryStage_is_base_or_height_of_chord G φ P s output) output
  have hJets := ordinaryToCylindricalContinuationEndJets G φ edge hRef upper hUpper hR aC hOrd hCyl
  have hEnd := hJets.1 P s (s,false) K b _ _ (fun _ _ ↦ ⟨rfl,hTrack⟩)
    (fun _ _ ↦ ⟨rfl,rfl⟩) u
  let output' := ordinaryChord_asCompactIncoming G edge hR s output
  have hSpecMinus' : EndSpectralRealization A X Y (chordFlow A 0) output' gapMinus :=
    compactIncoming_spectral_of_sameChord
      (g := output) (g' := output') rfl
      (NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s).symm hSpecMinus
  exact exists_compactTraceEndPhysicalFredholm G φ edge hR small (s,false) K b
    (input := input) (output := output') u hWeightPlus hWeightMinus hSpecPlus hSpecMinus' hEnd

theorem exists_retainedIncomingToOrdinaryPhysicalFredholm
    (K : CompactContinuationFamily B A) (b : HilbertParameters)
    {input : mixedStageChord G A s}
    {output : nativeTraceEndFamilyChord G hR small edge B (s,false)}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val) :
    FixedPairFredholmWitness X Y K.family b δ u.map input.val output.val := by
  have hTrack := compactIncoming_support_eq edge hR s
  obtain ⟨_,hWeightMinus,hSpecMinus,_⟩ := (hCyl.2 (s,false)).2.2.1 output
  obtain ⟨gapPlus,hWeightPlus,hSpecPlus⟩ := ordinaryCompactSpectra_at_retainedWeight G φ P (hOrd P) s
    (ordinaryStage_is_base_or_height_of_chord G φ P s input) input
  have hJets := ordinaryToCylindricalContinuationEndJets G φ edge hRef upper hUpper hR aC hOrd hCyl
  have hEnd := hJets.2.1 P s (s,false) K b _ _ (fun _ _ ↦ ⟨rfl,rfl⟩)
    (fun _ _ ↦ ⟨rfl,hTrack⟩) u
  let input' := ordinaryChord_asCompactIncoming G edge hR s input
  have hSpecPlus' : EndSpectralRealization A X Y (chordFlow A 0) input' gapPlus :=
    compactIncoming_spectral_of_sameChord
      (g := input) (g' := input') rfl
      (NativeSelectedContinuationSection.nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s).symm hSpecPlus
  exact exists_compactTraceEndPhysicalFredholm G φ edge hR small (s,false) K b
    (input := input') (output := output) u hWeightPlus hWeightMinus hSpecPlus' hSpecMinus hEnd

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
