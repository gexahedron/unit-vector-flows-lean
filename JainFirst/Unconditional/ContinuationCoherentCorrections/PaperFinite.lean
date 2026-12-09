module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.OriginalCarriers

/-!
# One finite Newton construction on the actual original paper carrier

The index remembers the original problem, its stored family member and
its existing signed matched-pair index. The geometric reader is literally
the corresponding supplied retained frame. Original preglue residuals are
discharged by their proved paper theorem in every branch.

The carrier predecessor supplies a finite selection of allowed native
representatives. The type of all parametrized strips is not assumed finite.
The constructor is applied once to this selection, so one common radius,
rate, estimate and neck threshold precede every selected breaking and neck.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Paper

open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => HilbertParameters

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

local instance finitePaperTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance finitePaperTraceManifold :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Stored member and signed matched pair of this literal original problem.
No finiteness is asserted of this ambient index. -/
def PaperBreakingIndex (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Type :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .compactPhysical _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .compactFinal _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .ordinaryToIncoming _ _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .incomingToOrdinary _ _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .selectedCompact _ _ _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ Σ c : Λ, CompactBreakingIndex (T c)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ Σ c : Λ, MovingBreakingIndex (T c)

/-- The selected frame's original data, read without changing any field. -/
def paperOriginalFrame (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) →
      PaperBreakingIndex hQ W ordinaryAxes F aL δ problem T → OriginalFrameData δ :=
  match problem with
  | .ordinary _ _ _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .compactPhysical _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .compactFinal _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .ordinaryToIncoming _ _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .incomingToOrdinary _ _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .selectedCompact _ _ _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .selectedIncomingToOrdinary _ _ _ _ => fun T b ↦ compactOriginalFrame (T b.1) b.2
  | .selectedMoving _ _ _ _ _ _ => fun T b ↦ movingOriginalFrame (T b.1) b.2

/-- Every residual in the finite construction is discharged by the original
paper theorem, at its same packet weight and supplied retained frames. -/
theorem paperOriginalFrame_residual (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (b : PaperBreakingIndex hQ W ordinaryAxes F aL δ problem T) :
    ResidualDecay (paperOriginalFrame hQ W ordinaryAxes F aL δ problem T b).frames := by
  have hResidual := paperResidualBounds hQ W ordinaryAxes F aL hWeight problem T
  cases problem with
  | ordinary Pm Pp s Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | compactPhysical i Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | compactFinal i Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | ordinaryToIncoming P s Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | incomingToOrdinary P s Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | selectedCompact pm pp i Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | ordinaryToSelectedIncoming P s p Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | selectedIncomingToOrdinary P s p Kf =>
      exact compactOriginalFrame_residual (T b.1) (hResidual b.1) b.2
  | selectedMoving s he p c forward Kf =>
      exact movingOriginalFrame_residual (T b.1) (hResidual b.1) b.2

/-- Ambient index for all nine original paper cases. A finite selection is
supplied below; the ambient index and its Hilbert members are not finite. -/
abbrev AllPaperBreakingIndex (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (T : ∀ problem, RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) : Type :=
  Σ problem, PaperBreakingIndex hQ W ordinaryAxes F aL δ problem (T problem)

/-- Read a fixed selected representative in the original problem and sign. -/
def selectedPaperOriginalFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (T : ∀ problem, RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    {ι : Type} (selected : ι → AllPaperBreakingIndex hQ W ordinaryAxes F aL δ T)
    (i : ι) : OriginalFrameData δ :=
  paperOriginalFrame hQ W ordinaryAxes F aL δ (selected i).1
    (T (selected i).1) (selected i).2

/-- A single common construction for a finite selection of the actual
allowed original representatives. Both signs and all nine problem types
may occur together; every equation, inverse and phase is tied to the same
literal selected original frame. No residual estimate or correction is
an additional premise. The finite-carrier and inverse predecessors remain
explicit inputs, with the original packet weight unchanged. -/
theorem nonempty_paperFiniteCorrections (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (T : ∀ problem, RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    {ι : Type} [Finite ι]
    (selected : ι → AllPaperBreakingIndex hQ W ordinaryAxes F aL δ T)
    (phase : ∀ i, ∀ q : Ici
      (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T selected i).frames.start,
      framedSource (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T selected i).frames q
        →L[ℝ] ℝ)
    (A : ∀ i, FramedSliceInverse
      (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T selected i).frames (phase i)) :
    Nonempty (FiniteFramedCorrections
      (fun i ↦ (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T selected i).frames)
      phase A hWeight.1.1.1.le) := by
  apply nonempty_originalFrameData_corrections
    (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T selected) phase A
    hWeight.1.1.1.le
  intro i
  exact paperOriginalFrame_residual hQ W ordinaryAxes F aL hWeight
    (selected i).1 (T (selected i).1) (selected i).2

/-- Apply the producer to every representative in the entire supplied
allowed original carrier. The carrier action supplies its finiteness;
using its subtype and canonical inclusion makes coverage of the whole
carrier literal. There is no separate sampling or coverage premise. -/
theorem nonempty_wholePaperCarrierCorrections (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (T : ∀ problem, RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (allowed : Set (AllPaperBreakingIndex hQ W ordinaryAxes F aL δ T))
    (hfinite : allowed.Finite)
    (phase : ∀ i : allowed, ∀ q : Ici
      (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T (fun b : allowed ↦ b.val) i).frames.start,
      framedSource (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T (fun b : allowed ↦ b.val) i).frames q
        →L[ℝ] ℝ)
    (A : ∀ i : allowed, FramedSliceInverse
      (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T (fun b : allowed ↦ b.val) i).frames (phase i)) :
    Nonempty (FiniteFramedCorrections
      (fun i ↦ (selectedPaperOriginalFrames hQ W ordinaryAxes F aL δ T (fun b : allowed ↦ b.val) i).frames)
      phase A hWeight.1.1.1.le) := by
  letI : Fintype allowed := hfinite.fintype
  exact nonempty_paperFiniteCorrections hQ W ordinaryAxes F aL hWeight T
    (fun b : allowed ↦ b.val) phase A

end Paper

end JainFirst.Unconditional.ContinuationCoherentCorrections
