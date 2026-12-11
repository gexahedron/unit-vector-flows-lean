module

public import JainFirst.Pairwise.NativeCylindricalOriginalDirectionalFredholm
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
import all JainFirst.Pairwise.CylindricalGraphBraneAttachment
import all JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
import all JainFirst.NativeInterface.V2.Data

/-!
The actual selected outgoing and incoming cylindrical members already retain
identity-flow spectral realizations at the original packet weight. This
attachment reads those clauses for the complete original end chords and
uses the supplied physical strip family, tube, frame, and weighted section.

The named branes are identified with the literal embedding-brane records.
Only endpoint-membership proofs of the full chord maps are relabelled.
No new weight, parameter, physical frame, tube, or section is selected.
Surjectivity of the supplied original weighted section remains its explicit
regularity input.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis
open GraphTrace NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeCylindricalReindex CylindricalGraphBraneAttachment
  NativeCylindricalMemberCapAssembly NativeCylindricalCommonWeightPicker
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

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
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef Up hUp a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The original complete-weight certificate supplies the actual end spectra
for either allowed profile of the same retained member. The family and
section are supplied before this conclusion; the conclusion applies to
their literal full symbol and trace planes. -/
theorem selected_cylindrical_originalDirectional_rightInverse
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
    {input output : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W bEnd s bCyl) input output) :
    let j₀ := lowerEmbedding G φ edge P₀ hprofile
    let j₁ := upperEmbedding edge hR s
    let h₀ : ∀ t, u.map (t, chordStart) ∈ range j₀ := fun t ↦
      mixedStageCobordismRelative_mem_range_of_eq j₀
        (lowerEmbedding_range G φ edge P₀ hprofile) (u.atLower t)
    let h₁ : ∀ t, u.map (t, chordFinish) ∈ range j₁ := fun t ↦
      mixedStageCobordismRelative_mem_range_of_eq j₁
        (upperEmbedding_range edge hR s) (u.atUpper t)
    ∀ {r η : ℝ}
      (K : MixedStageCobordismRelativeUniformStripFamily RD j₀ j₁ u h₀ h₁ r η)
      (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W bEnd s bCyl)
        K.tube δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map K.frame.frame h₀ h₁)),
      Surjective C.linearization →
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
  classical
  intro j₀ j₁ h₀ h₁ r η K C hOnto
  let Datum := retainedData hQ W bEnd s bCyl
  let lo := lowerBrane G φ edge P₀ hprofile
  let hi := upperBrane edge hR s
  have hLo : cobordismFixedBoundary_embeddingBrane j₀ = lo := rfl
  have hHi : cobordismFixedBoundary_embeddingBrane j₁ = hi := rfl
  have hRates : EdgeMemberSpectralRateWeight hQ W s hprofile δ := by
    rcases hWeight with ⟨_, _, _, _, _, hOut, hIn, _, _, _, _⟩
    rcases hProfile with h | ⟨h, he⟩
    · subst profile
      exact hOut s
    · subst profile
      exact hIn s he
  have hZero : ∀ t x, Datum.hamiltonian (t, x) = 0 :=
    retainedData_hamiltonian_zero hQ W s bEnd bCyl
  have hFace (b : Bool) (t : ChordInterval) :
      u.map (side b, t) = u.map (side b, mid) := by
    cases b
    · exact ((u.atOutput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero output t)).trans
          ((u.atOutput mid).trans
            (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero output mid)).symm
    · exact ((u.atInput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero input t)).trans
          ((u.atInput mid).trans
            (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero input mid)).symm
  let originalEnd (b : Bool) := if b then input else output
  let g (b : Bool) : HamiltonianChord Datum (range j₀) (range j₁) :=
    ⟨(originalEnd b).val,
      mixedStageCobordismRelative_mem_range_of_eq j₀
        (lowerEmbedding_range G φ edge P₀ hprofile) (originalEnd b).property.1,
      mixedStageCobordismRelative_mem_range_of_eq j₁
        (upperEmbedding_range edge hR s) (originalEnd b).property.2.1,
      (originalEnd b).property.2.2⟩
  have hPoint (b : Bool) : u.map (side b, mid) = (g b).val chordStart := by
    cases b
    · exact (u.atOutput mid).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero output mid)
    · exact (u.atInput mid).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero input mid)
  have hLowerPoint (b : Bool) : ∃ p, j₀ p = u.map (side b, mid) := by
    obtain ⟨p, hp⟩ := (g b).property.1
    exact ⟨p, hp.trans (hPoint b).symm⟩
  have hUpperPoint (b : Bool) : ∃ q, j₁ q = u.map (side b, mid) := by
    obtain ⟨q, hq⟩ := (g b).property.2.1
    exact ⟨q, (hq.trans
      (Native.Gluing.chord_constant_of_zeroHamiltonian Datum hZero (g b)
        chordFinish)).trans (hPoint b).symm⟩
  choose p hp using hLowerPoint
  choose q hq using hUpperPoint
  have hSpectral (b : Bool) :
      ∃ gap, JainFirst.NativeInterface.AdmissibleWeight δ gap ∧
        EndSpectralRealization Datum
          (cobordismFixedBoundary_embeddingBrane j₀)
          (cobordismFixedBoundary_embeddingBrane j₁)
          (fun _ x ↦ x) (g b) gap := by
    let namedChord : HamiltonianChord Datum lo.support hi.support := g b
    obtain ⟨gap, hGap, hSpec⟩ := (hRates bEnd bCyl namedChord).1
    refine ⟨gap, hGap, ?_⟩
    rw [hLo, hHi]
    exact hSpec
  choose gap hAdmissible hSpec using hSpectral
  have hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)
  obtain ⟨_, _, _, _, hWhole⟩ :=
    exists_cobordismFixedBoundary_originalSpectralDirectional_rightInverse
      h₀ h₁ C hω K.profile.area
      (lowerBrane_isLagrangian G φ edge P₀ hprofile)
      (upperBrane_isLagrangian edge hR s)
      u.smooth K.profile.rate_pos hFace K.profile.readout K.profile.matrix
      p q hp hq g hPoint gap (fun b ↦ (hAdmissible b).2) hSpec hOnto
  exact hWhole

end JainFirst.Pairwise
