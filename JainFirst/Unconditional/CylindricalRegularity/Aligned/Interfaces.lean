module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm
public import JainFirst.Unconditional.CylindricalRegularity.Interfaces
public import JainFirst.Pairwise.MixedStageCobordismRelativeFamilyUniformSections

/-!
# Statements for stationary and cross regularity on the retained two-parameter families

This module fixes the exact consumer statements for the two blueprint actions
`cylindrical-test-curves--stationary-regularity` and
`cylindrical-test-curves--cross-regularity` on the literal retained two-parameter
families `CylindricalAlignedMembers.retainedFamily hQ W p s` and their members
`retainedData hQ W p s b = (retainedFamily hQ W p s).data b`, using the literal
boundary embeddings `lowerEmbedding` and `upperEmbedding` of
`CylindricalGraphBraneAttachment`.

It also provides the direct projection `physicalSections_of_uniformStripFamily`,
which extracts `MixedStageCobordismFamilyPhysicalSections` from any
`MixedStageCobordismRelativeUniformStripFamily` (and hence from `JointCountWindow`
of `cylindrical-test-curves--all-strip-fredholm`) without re-selecting frames,
tubes, or weight windows.
-/

@[expose] public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Aligned

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section PhysicalSectionBridge

variable {D : Type} [Fintype D]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Target D)}
  {j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D)}
  {A : StripData (form D)} {L₀ L₁ : Set (Target D)}
  {input output : HamiltonianChord A L₀ L₁}

/-- Any `MixedStageCobordismRelativeUniformStripFamily` already carries the exact
frame, end readout jets, matrix derivative bound, compact tube, and weighted
Fredholm sections required by `MixedStageCobordismFamilyPhysicalSections`, at the
very same window `(r, η)`. -/
def physicalSections_of_uniformStripFamily (u : Strip A input output)
    {h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀}
    {h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁} {r η : ℝ}
    (U : MixedStageCobordismRelativeUniformStripFamily D j₀ j₁ u h₀ h₁ r η) :
    MixedStageCobordismFamilyPhysicalSections D j₀ j₁ u h₀ h₁ r η where
  frame := U.frame
  endReadouts := U.profile_rate ▸ U.profile.readout
  matrixBound :=
    exists_cobordismFixedBoundary_boundedMatrixDerivative
      U.frame.matrix U.frame.matrix_smooth U.profile.rate_pos.le U.profile.matrix
  tube := U.tube
  weighted δ hδ hδη := by
    obtain ⟨C, hC⟩ := U.weighted δ hδ hδη
    exact ⟨C, hC.centre, hC.section_zero, hC.derivative, hC.fredholm⟩

end PhysicalSectionBridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance alignedInterfacesChartedInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance alignedInterfacesManifoldInst : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- A `CrossBlock` member selection on the single retained member `retainedData hQ W p s b`,
in a window `(r, η)`, using the literal lower and upper graph embeddings. -/
abbrev RetainedMemberSelection {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) (r η : ℝ) : Type :=
  MixedStageCobordismRelativeUniformFamilySelection RD
    (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η

/-- A `CrossBlock` member selection on every member `retainedData hQ W p s b` of the retained
family `retainedFamily hQ W p s`, fixed before the Hilbert parameter `b` in one window `(r, η)`. -/
abbrev RetainedMemberSelections {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (r η : ℝ) : Type :=
  ∀ b : HilbertParameters, RetainedMemberSelection hQ W hprofile p s b r η

/-- `CrossBlock.LevelRegular` at the literal retained member `retainedData hQ W p s b` and
literal graph embeddings. -/
abbrev RetainedLevelRegular {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ W hprofile p s b r η) (δ : ℝ)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output) : Prop :=
  CrossBlock.LevelRegular RD
    (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
    (upperEmbedding_range edge hR s) sel δ u

/-- Realized-chart stationary regularity of all retained members at a fixed weight `δ`:
for every end parameter `p`, every Hilbert parameter `b`, every stage `s` (outgoing) and
every proper stage `s` (`edge ∉ s`, incoming), every stationary strip of
`retainedData hQ W p s b` is regular in a realized native chart with the two literal
embedding branes. -/
def RetainedStationaryActualAt (δ : ℝ) : Prop :=
  (∀ (p : HilbertParameters) (s : Finset E) (b : HilbertParameters)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output),
    ¬ u.Nonstationary →
    ActualStripStateRegular
      (cobordismFixedBoundary_embeddingBrane
        (lowerEmbedding G φ edge (P (∅, false))
          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
      (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u) ∧
  (∀ (p : HilbertParameters) (s : Finset E), edge ∉ s → ∀ (b : HilbertParameters)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output),
    ¬ u.Nonstationary →
    ActualStripStateRegular
      (cobordismFixedBoundary_embeddingBrane
        (lowerEmbedding G φ edge (P (∅, false))
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
      (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u)

/-- Selection-level stationary regularity of all retained members at a fixed weight `δ`:
for every end parameter `p`, every stage `s` (outgoing) and proper stage `s` (`edge ∉ s`,
incoming), every Hilbert parameter `b`, every window `(r, η)` with `δ < η` and every
member selection `sel`, every stationary strip of `retainedData hQ W p s b` is
`CrossBlock.LevelRegular` for `sel` at `δ`. -/
def RetainedStationaryRegularAt (δ : ℝ) : Prop :=
  (∀ (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ W
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b r η),
    δ < η →
    ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      ¬ u.Nonstationary →
      RetainedLevelRegular hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b sel δ u) ∧
  (∀ (p : HilbertParameters) (s : Finset E), edge ∉ s → ∀ (b : HilbertParameters) {r η : ℝ}
    (sel : RetainedMemberSelection hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b r η),
    δ < η →
    ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      ¬ u.Nonstationary →
      RetainedLevelRegular hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b sel δ u)

/-- **Blueprint statement of `cylindrical-test-curves--stationary-regularity`:**
one positive cap `β > 0`, fixed before the end tuple `p*`, the selections, the weight `δ`,
and the Hilbert parameter `b`, below which every stationary strip of every retained member
`retainedData hQ W p s b` is `CrossBlock.LevelRegular` for every selection in a window
containing `δ`, for the outgoing profile at every stage and the incoming profile at every
proper stage (`edge ∉ s`). -/
def RetainedStationaryRegularity : Prop :=
  ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → RetainedStationaryRegularAt hQ W δ

/-- Realized-chart cross regularity of the retained families `retainedFamily hQ W p s` at a
fixed weight `δ` and end parameter `p`: residually many parameters `b` make every cross strip
of `retainedData hQ W p s b` regular in a realized native chart with the two literal embedding
branes, for the outgoing profile at every stage and the incoming profile at every proper stage. -/
def RetainedCrossActualAt (δ : ℝ) (p : HilbertParameters) : Prop :=
  (∀ s : Finset E, ∀ᶠ b in residual HilbertParameters,
    ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      StripClass.cross.mem u →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u) ∧
  (∀ s : Finset E, edge ∉ s → ∀ᶠ b in residual HilbertParameters,
    ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
      (u : Strip (retainedData hQ W p s b) input output),
      StripClass.cross.mem u →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P (∅, false))
            (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u)

/-- Selection-level cross regularity of the retained families `retainedFamily hQ W p s` at a
fixed weight `δ` and end parameter `p` (in particular `p*`): for every member selection fixed
before the parameter in a window `(r, η)` with `δ < η`, residually many parameters `b` make
every cross strip of `retainedData hQ W p s b` `CrossBlock.LevelRegular` for `sel b` at `δ`,
for the outgoing profile at every stage and the incoming profile at every proper stage
(`edge ∉ s`). -/
def RetainedCrossRegularAt (δ : ℝ) (p : HilbertParameters) : Prop :=
  (∀ (s : Finset E) {r η : ℝ}
    (sel : RetainedMemberSelections hQ W
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s r η),
    δ < η →
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        StripClass.cross.mem u →
        RetainedLevelRegular hQ W
          (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) p s b (sel b) δ u) ∧
  (∀ (s : Finset E), edge ∉ s → ∀ {r η : ℝ}
    (sel : RetainedMemberSelections hQ W
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s r η),
    δ < η →
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)}
        (u : Strip (retainedData hQ W p s b) input output),
        StripClass.cross.mem u →
        RetainedLevelRegular hQ W
          (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) p s b (sel b) δ u)

/-- **Uniform-cap form of `cylindrical-test-curves--cross-regularity`:**
one positive cap `β > 0`, fixed before `δ`, `p*`, the selections, and `b`, such that for every
weight `0 < δ < β` and every end parameter `p` (in particular `p*`), `RetainedCrossRegularAt`
holds for the retained families `retainedFamily hQ W p s`. -/
def RetainedCrossRegularity : Prop :=
  ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ p : HilbertParameters,
    RetainedCrossRegularAt hQ W δ p

end JainFirst.Unconditional.CylindricalRegularity.Aligned
