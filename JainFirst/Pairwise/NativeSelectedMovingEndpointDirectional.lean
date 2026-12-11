module

public import JainFirst.Pairwise.NativeSelectedMovingEndpointBranes
public import JainFirst.Pairwise.NativeSelectedCylindricalDirectionalWitness
public import JainFirst.Floer.StripCore

/-!
# Literal moving endpoints in the original cylindrical selections

The selected moving family has the same retained autonomous datum at both
ends. Its original moving profile chooses the outgoing or incoming stage
selection according to the source endpoint and the original orientation.

Only boundary membership proofs are transported. The complete chord maps,
the closed-strip map, equation, smoothness and energy certificate are reused.
The final theorem is universal in the supplied original certified C on that
same selected family. No independent regularity witness is substituted for C.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedMovingEndpointDirectional

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis
open GraphTrace NativeCylindricalGraph NativeCylindricalOriginalEnds
  NativeCylindricalReindex CylindricalGraphBraneAttachment
  NativeCylindricalCommonWeightPicker NativeCylindricalSelectedAllStripRegularity
  NativeCylindricalSelectedComparison NativeSelectedContinuationRegularity
  NativeSelectedCylindricalDirectionalWitness NativeSelectedMovingEndpointBranes
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary
  Unconditional.CylindricalAlignedMembers Unconditional.CylindricalRegularity.Aligned

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Positive is the actual input/source-finish endpoint. -/
def movingEndpoint (positive : Bool) : ChordInterval :=
  if positive then chordFinish else chordStart

/-- The original moving clock selects outgoing at the forward negative
endpoint and the reverse positive endpoint. -/
def movingEndpointOutgoing (forward positive : Bool) : Bool :=
  if positive then !forward else forward

section Profiles

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- One of the two original buffered profiles, without selecting a new window. -/
def selectedEndpointProfile (outgoing : Bool) : ℝ → ℝ :=
  if outgoing then (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile
  else (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile

theorem contDiff_selectedEndpointProfile (outgoing : Bool) :
    ContDiff ℝ ∞ (selectedEndpointProfile W outgoing) := by
  cases outgoing
  · exact contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      (-(NativeCylindricalAdmissible.bufferedWindow W).C - 2)
  · exact contDiff_cylindricalTestProfile
      (NativeCylindricalAdmissible.bufferedWindow W).H
      ((NativeCylindricalAdmissible.bufferedWindow W).C + 1)

/-- Exact profile readback in all four endpoint/orientation cases. -/
theorem movingEndpoint_profile_eq (forward positive : Bool) :
    movingProfile (NativeCylindricalAdmissible.bufferedWindow W) forward
        (movingEndpoint positive) =
      selectedEndpointProfile W (movingEndpointOutgoing forward positive) := by
  cases positive
  · exact movingProfile_start_eq (NativeCylindricalAdmissible.bufferedWindow W) forward
  · cases forward
    · exact movingProfile_finish_eq (NativeCylindricalAdmissible.bufferedWindow W) false
    · exact movingProfile_finish_eq (NativeCylindricalAdmissible.bufferedWindow W) true

end Profiles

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

/-- The complete moving lower BraneData is the actual canonical endpoint
record. This includes its embedding and tangent data, not only its support. -/
theorem movingEndpoint_lowerBrane_eq (W : NativeCylindricalTestWindow hR)
    (forward positive : Bool) :
    regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a)
      hRef Up hUp (NativeCylindricalAdmissible.bufferedWindow W) forward
        (movingEndpoint positive) =
    lowerBrane G φ edge P₀
      (contDiff_selectedEndpointProfile W (movingEndpointOutgoing forward positive)) := by
  cases positive
  · cases forward
    · exact movingLowerBrane_start_eq (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp (NativeCylindricalAdmissible.bufferedWindow W) false
    · exact movingLowerBrane_start_eq (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp (NativeCylindricalAdmissible.bufferedWindow W) true
  · cases forward
    · exact movingLowerBrane_finish_eq (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp (NativeCylindricalAdmissible.bufferedWindow W) false
    · exact movingLowerBrane_finish_eq (G := G) (φ := φ) (edge := edge) (a := a)
        hRef Up hUp (NativeCylindricalAdmissible.bufferedWindow W) true

omit [Fintype V] in
/-- The actual moving lower support uses that same canonical profile. -/
theorem movingEndpoint_track_eq (W : NativeCylindricalTestWindow hR)
    (forward positive : Bool) :
    movingLowerTrack G edge hRef Up hUp
        (NativeCylindricalAdmissible.bufferedWindow W) a forward
        (movingEndpoint positive) =
      L₀ (selectedEndpointProfile W (movingEndpointOutgoing forward positive)) := by
  change cobordismFixedBoundaryLower
    (movingProfile (NativeCylindricalAdmissible.bufferedWindow W) forward
      (movingEndpoint positive))
    (compactSupport edge (originalMovedLower G hRef Up hUp a)) = _
  rw [movingEndpoint_profile_eq]

/-- The full upper record is fixed at the chosen actual endpoint. -/
theorem movingEndpoint_upperBrane_eq (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (forward positive : Bool) :
    regularityMovingUpperBrane (edge := edge)
        (NativeCylindricalAdmissible.bufferedWindow W) s forward
        (movingEndpoint positive) =
      upperBrane edge hR s :=
  movingUpperBrane_eq (NativeCylindricalAdmissible.bufferedWindow W)
    forward s (movingEndpoint positive)

/-- The canonical family is the supplied outgoing/incoming selection.
The incoming condition is the original selectedMoving stage condition. -/
def selectedEndpointSelection
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    {bEnd : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ W bEnd δ)
    (s : Finset E) (he : edge ∉ s) (bCyl : HilbertParameters) (outgoing : Bool) :
    RetainedMemberSelection hQ W (contDiff_selectedEndpointProfile W outgoing)
      bEnd s bCyl
      (if outgoing then S.outRadius s else S.inRadius s he)
      (if outgoing then S.outLimit s else S.inLimit s he) := by
  cases outgoing
  · exact S.inSelect s he bCyl
  · exact S.outSelect s bCyl

/-- Regularity is projected from the same original stage parameter. -/
theorem selectedEndpointSelection_regular
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    {bEnd : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ W bEnd δ)
    (s : Finset E) (he : edge ∉ s) (bCyl : HilbertParameters)
    (hRegular : SelectedStageParameterRegular hQ W S s bCyl) (outgoing : Bool) :
    RetainedProfileRegular hQ W (contDiff_selectedEndpointProfile W outgoing)
      bEnd s bCyl (selectedEndpointSelection hQ W S s he bCyl outgoing) δ := by
  cases outgoing
  · exact hRegular.2 he
  · exact hRegular.1

/-- Re-express the original full chord in the literal canonical endpoint
supports. Its map, smoothness and Hamiltonian equation are unchanged. -/
def selectedMovingEndpointChord
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    (bEnd : HilbertParameters) (s : Finset E) (bCyl : HilbertParameters)
    (forward positive : Bool)
    (g : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (movingLowerTrack G edge hRef Up hUp
        (NativeCylindricalAdmissible.bufferedWindow W) a forward
        (movingEndpoint positive))
      (upperBrane edge hR s).support) :
    HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (L₀ (selectedEndpointProfile W (movingEndpointOutgoing forward positive))) (L₁ s) :=
  ⟨g.val, (movingEndpoint_track_eq (G := G) (edge := edge) (a := a) W forward positive) ▸
      g.property.1,
    (upperBrane_support edge hR s) ▸ g.property.2.1, g.property.2.2⟩

theorem selectedMovingEndpointChord_val
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    (bEnd : HilbertParameters) (s : Finset E) (bCyl : HilbertParameters)
    (forward positive : Bool)
    (g : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (movingLowerTrack G edge hRef Up hUp
        (NativeCylindricalAdmissible.bufferedWindow W) a forward
        (movingEndpoint positive))
      (upperBrane edge hR s).support) :
    (selectedMovingEndpointChord hQ W bEnd s bCyl forward positive g).val = g.val := rfl

/-- The autonomous endpoint strip keeps its original map and every analytic
field. Only the two boundary membership proofs are transported. -/
def selectedMovingEndpointStrip
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    (bEnd : HilbertParameters) (s : Finset E) (bCyl : HilbertParameters)
    (forward positive : Bool)
    {input output : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (movingLowerTrack G edge hRef Up hUp
        (NativeCylindricalAdmissible.bufferedWindow W) a forward
        (movingEndpoint positive))
      (upperBrane edge hR s).support}
    (u : Strip (retainedData hQ W bEnd s bCyl) input output) :
    Strip (retainedData hQ W bEnd s bCyl)
      (selectedMovingEndpointChord hQ W bEnd s bCyl forward positive input)
      (selectedMovingEndpointChord hQ W bEnd s bCyl forward positive output) where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := fun c ↦
    (movingEndpoint_track_eq (G := G) (edge := edge) (a := a) W forward positive) ▸ u.atLower c
  atUpper := fun c ↦ (upperBrane_support edge hR s) ▸ u.atUpper c
  smooth := u.smooth
  equation := u.equation
  finiteEnergy := u.finiteEnergy

theorem selectedMovingEndpointStrip_map
    (hQ : EndMembers G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (W : NativeCylindricalTestWindow hR)
    (bEnd : HilbertParameters) (s : Finset E) (bCyl : HilbertParameters)
    (forward positive : Bool)
    {input output : HamiltonianChord (retainedData hQ W bEnd s bCyl)
      (movingLowerTrack G edge hRef Up hUp
        (NativeCylindricalAdmissible.bufferedWindow W) a forward
        (movingEndpoint positive))
      (upperBrane edge hR s).support}
    (u : Strip (retainedData hQ W bEnd s bCyl) input output) :
    (selectedMovingEndpointStrip hQ W bEnd s bCyl forward positive u).map = u.map := rfl

/-- Both actual moving endpoints, in either orientation, use the original
retained datum and a supplied C from the same canonical family. The packet
supplies the spectral interval; the original regularity parameter supplies
onto. No new cap, weight, member, chart or inverse premise is introduced. -/
theorem movingEndpoint_originalSection_directional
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
      ∀ α : ℝ, |α| ≤ δ →
        (stripJetOperator 0
          (cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁) 4
          (stripDirectionalSymbol C.centreSymbol α)).IsFredholm ∧
        ∃ rightInverse : StripLp (E := Fibre) 4 →L[ℝ]
            StripW1p 0
              (cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁) 4,
          (stripJetOperator 0
            (cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁) 4
            (stripDirectionalSymbol C.centreSymbol α)).comp rightInverse =
              ContinuousLinearMap.id ℝ _ := by
  intro outgoing v j₀ j₁ h₀ h₁ K C hC
  have hProfile :
      selectedEndpointProfile W outgoing =
          (NativeCylindricalAdmissible.bufferedWindow W).outgoingProfile ∨
      (selectedEndpointProfile W outgoing =
          (NativeCylindricalAdmissible.bufferedWindow W).incomingProfile ∧ edge ∉ s) := by
    cases outgoing
    · exact Or.inr ⟨rfl, he⟩
    · exact Or.inl rfl
  have hAll := selectedEndpointSelection_regular hQ W S s he bCyl hRegular outgoing
  exact originalSection_directional_of_retainedLevelRegular hQ W hWeight s bEnd bCyl
    (contDiff_selectedEndpointProfile W outgoing) hProfile
    (selectedEndpointSelection hQ W S s he bCyl outgoing) v (hAll.2.2 v) C hC

end JainFirst.Pairwise.NativeSelectedMovingEndpointDirectional
