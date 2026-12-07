module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
import all JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-! Compact continuation on each particular retained cylindrical end pair,
physical and final. This includes outgoing uppers at their own genuine
fixed brane; it does not interpolate unrelated stage branes or equate
two independently moved lowers. The final chords are the literal native
chords of the published final-frame equivalence. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData
open Unconditional.ContinuationEndJets Unconditional.ContinuationWeight
open GraphTrace NativeCylindricalOriginalEnds NativeCylindricalReindex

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
  (i : Finset E × Bool) {δ : ℝ}
  (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR aC δ)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" => nativeTraceEndStageBrane hR small edge i
local notation "X" => graphBranes G φ Floer.V2.Label.vertex
local notation "A" => originalHeightData hRef upper hUpper aC i
local notation "B" => originalFinalData hRef upper hUpper aC i
local notation "σ" => sphereProductForm_isSymplectic (Dart E)

include hCyl

/-- Both actual physical end gaps and jet rates come from the already
retained compact pair, including its genuine outgoing upper when i.2. -/
theorem exists_retainedCompactCylindricalPhysicalFredholm
    (K : CompactContinuationFamily A A) (b : HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR small edge A i}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val) :
    FixedPairFredholmWitness X Y K.family b δ u.map input.val output.val := by
  obtain ⟨_,hWeightPlus,hSpecPlus,_⟩ := (hCyl.2 i).2.2.1 input
  obtain ⟨_,hWeightMinus,hSpecMinus,_⟩ := (hCyl.2 i).2.2.1 output
  obtain ⟨rp,hrp,hδp,hJetp⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
    hUpper hR aC i hCyl false (s₀ := 1) (K.family.exact_positive b) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := cylindricalCompact_physical_endJetsAt G φ edge hRef upper
    hUpper hR aC i hCyl true (s₀ := 0) (K.family.exact_negative b) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) u output rfl
  have hEnd : ContinuationStripFullEndJets u δ :=
    ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,continuationGlobalClosedStripJets_of_twoEnds u
      input.property.2.2.1 output.property.2.2.1 hrp hrn hJetp hJetn⟩
  exact exists_compactTraceEndPhysicalFredholm G φ edge hR small i K b
    (input := input) (output := output) u hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEnd

/-- All actual chords of the literal moved-lower pair inherit the same
retained final-time spectral witness, not a spectral cap reselected there. -/
theorem retainedCompactCylindricalFinalSpectra
    (g' : HamiltonianChord B (chordFinalLower A G.vertexConstraint) (Y).support) :
    ∃ gap, AdmissibleWeight δ gap ∧ EndSpectralRealization B (chordFinalLowerBrane A X) Y (chordFlow B 0) g' gap := by
  let g : nativeTraceEndFamilyChord G hR small edge A i := (chordFinalFrameChordEquiv A (σ)).symm g'
  have hg : chordFinalFrameChord A (σ) g = g' := by
    rw [← chordFinalFrameChordEquiv_apply]
    exact (chordFinalFrameChordEquiv A (σ)).apply_symm_apply g'
  obtain ⟨gap,hGap,_,hEnd⟩ := (hCyl.2 i).2.2.1 g
  have hZero : ∀ t x, (B).hamiltonian (t,x) = 0 :=
    originalFinalData_hamiltonian hRef upper hUpper aC i
  have hSpec : EndSpectralRealization B (chordFinalLowerBrane A X) Y (chordFlow B 0)
      (chordFinalFrameChord A (σ) g) gap :=
    compactSpectral_of_identityFlow B (σ).isNondegenerate hZero
      (chordFinalFrameChord A (σ) g) (chordFinalLowerBrane A X) Y hEnd
  exact ⟨gap,hGap,hg ▸ hSpec⟩

theorem exists_retainedCompactCylindricalFinalFredholm
    (K : CompactContinuationFamily B B) (b : HilbertParameters)
    {input output : HamiltonianChord B (chordFinalLower A G.vertexConstraint) (Y).support}
    (u : ContinuationStrip (K.family.data b) (fun _ ↦ chordFinalLower A G.vertexConstraint)
      (fun _ ↦ (Y).support) input.val output.val) :
    FixedPairFredholmWitness (chordFinalLowerBrane A X) Y K.family b δ u.map input.val output.val := by
  obtain ⟨_,hWeightPlus,hSPlus⟩ := retainedCompactCylindricalFinalSpectra G φ edge hRef upper hUpper hR aC i hCyl input
  obtain ⟨_,hWeightMinus,hSMinus⟩ := retainedCompactCylindricalFinalSpectra G φ edge hRef upper hUpper hR aC i hCyl output
  obtain ⟨rp,hrp,hδp,hJetp⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper hUpper hR aC i
    hCyl false (s₀ := 1) (K.family.exact_positive b) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u input rfl
  obtain ⟨rn,hrn,hδn,hJetn⟩ := cylindricalCompact_final_endJetsAt G φ edge hRef upper hUpper hR aC i
    hCyl true (s₀ := 0) (K.family.exact_negative b) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u output rfl
  have hEnd : ContinuationStripFullEndJets u δ :=
    ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,continuationGlobalClosedStripJets_of_twoEnds u
      input.property.2.2.1 output.property.2.2.1 hrp hrn hJetp hJetn⟩
  exact exists_compactTraceEndFinalFredholm G φ edge hR small i A K b u hWeightPlus hWeightMinus hSPlus hSMinus hEnd

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
