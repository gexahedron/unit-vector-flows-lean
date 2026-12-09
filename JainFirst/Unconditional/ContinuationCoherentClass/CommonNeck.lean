module

public import JainFirst.Unconditional.ContinuationCoherentClass.Paper
public import JainFirst.Unconditional.ContinuationCoherentClass.Choices
public import JainFirst.Unconditional.ContinuationCoherentClass.MovingChoicesInstalled

/-!
# One later neck for the original finite continuation breaking carriers

The index type below may be the disjoint union of the finite allowed
carriers of every required continuation problem. Each entry stores its
original problem, member, matched pair and retained frame family. The
class theorem is proved before any correction is chosen, so it applies
to the same coherent phase-sliced correction without changing its state,
equation, endpoints, inverse, constants or weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise JainFirst.NativeInterface.V2
  ContinuationBreakingFrames ContinuationBreakingPreglue ContinuationJets
  ContinuationData ContinuationWeight OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  CylindricalEndData CylindricalEndData.Boundary CylindricalAlignedMembers

open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker (OriginalPacketCylindricalWeight)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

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

attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- An original member and matched breaking of one of the nine original
paper problems. This is data only: there is no target class assumption. -/
def PaperBreakingChoice (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Type :=
  match problem with
  | .ordinary _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .compactPhysical _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .compactFinal _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .ordinaryToIncoming _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .incomingToOrdinary _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .selectedCompact _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .selectedIncomingToOrdinary _ _ _ _ => fun T ↦ Σ b : Λ, CompactBreakingChoice (T b)
  | .selectedMoving _ _ _ _ _ _ => fun T ↦ Σ c : Λ, MovingBreakingChoice (T c)

/-- At an admitted neck every regional correction of this exact original
breaking has the component sum when read as the same native strip.
For moving tracks, the exact installed coefficient labels and original
analytic map are both retained. -/
def PaperBreakingClassAt (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem) →
      PaperBreakingChoice hQ W ordinaryAxes F aL δ problem T → ℝ → Prop :=
  match problem with
  | .ordinary _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .compactPhysical _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .compactFinal _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .ordinaryToIncoming _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .incomingToOrdinary _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .selectedCompact _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .ordinaryToSelectedIncoming _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .selectedIncomingToOrdinary _ _ _ _ => fun T q neck ↦ CompactBreakingClassAt (T q.1) q.2 neck
  | .selectedMoving s _ _ _ forward Kf => fun T q neck ↦
      SelectedMovingInstalledBreakingClassAt G φ edge hRef Up hUp hR
        (NativeCylindricalAdmissible.bufferedWindow W) a s forward Kf q.1 (T q.1) q.2 neck

/-- The actual geometry theorem supplies the eventual class identity of
each original breaking. No class identity is assumed by this consumer. -/
theorem paperBreakingChoice_tail (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (T : RetainedPaperFrames hQ W ordinaryAxes F aL δ problem)
    (q : PaperBreakingChoice hQ W ordinaryAxes F aL δ problem T) :
    ∀ᶠ neck : ℝ in atTop, PaperBreakingClassAt hQ W ordinaryAxes F aL δ problem T q neck := by
  have hClass := paperClassAddition hQ W ordinaryAxes F aL problem T
  cases problem with
  | ordinary Pm Pp s Kf => exact (hClass q.1).choice_tail q.2
  | compactPhysical i Kf => exact (hClass q.1).choice_tail q.2
  | compactFinal i Kf => exact (hClass q.1).choice_tail q.2
  | ordinaryToIncoming P s Kf => exact (hClass q.1).choice_tail q.2
  | incomingToOrdinary P s Kf => exact (hClass q.1).choice_tail q.2
  | selectedCompact pm pp i Kf => exact (hClass q.1).choice_tail q.2
  | ordinaryToSelectedIncoming P s p Kf => exact (hClass q.1).choice_tail q.2
  | selectedIncomingToOrdinary P s p Kf => exact (hClass q.1).choice_tail q.2
  | selectedMoving s he p b forward Kf =>
      exact selectedMovingInstalledChoice_tail G φ edge hRef Up hUp hR
        (NativeCylindricalAdmissible.bufferedWindow W) a s forward Kf q.1 (T q.1) q.2

/-- One common later neck for all the original finite allowed carriers
at once. The caller supplies the original data and exact retained frames.
Only the lower neck bound changes; all regional states are still quantified
universally, so the chosen coherent corrections are preserved literally. -/
theorem finite_paper_breakings_common_neck (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    {ι : Type} [Finite ι]
    (problem : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (T : ∀ i, RetainedPaperFrames hQ W ordinaryAxes F aL δ (problem i))
    (q : ∀ i, PaperBreakingChoice hQ W ordinaryAxes F aL δ (problem i) (T i))
    (N : ℝ) :
    ∃ M : ℝ, N ≤ M ∧ ∀ neck : ℝ, M ≤ neck →
      ∀ i, PaperBreakingClassAt hQ W ordinaryAxes F aL δ (problem i) (T i) (q i) neck := by
  have hAll : ∀ᶠ neck : ℝ in atTop,
      ∀ i, PaperBreakingClassAt hQ W ordinaryAxes F aL δ (problem i) (T i) (q i) neck :=
    eventually_all.2 fun i ↦
      paperBreakingChoice_tail hQ W ordinaryAxes F aL (problem i) (T i) (q i)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hAll
  exact ⟨max N N₀, le_max_left _ _, fun neck hneck ↦
    hN₀ neck ((le_max_right N N₀).trans hneck)⟩

/-- The same common-neck theorem for the canonical retained family. The
principal theorem above permits the exact family refined by the coherent
correction producer, with no second choice of analytical data. -/
theorem retained_finite_paper_breakings_common_neck
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    {ι : Type} [Finite ι]
    (problem : ι → PaperContinuation hQ W ordinaryAxes F aL)
    (q : ∀ i, PaperBreakingChoice hQ W ordinaryAxes F aL δ (problem i)
      (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le (problem i)))
    (N : ℝ) :
    ∃ M : ℝ, N ≤ M ∧ ∀ neck : ℝ, M ≤ neck →
      ∀ i, PaperBreakingClassAt hQ W ordinaryAxes F aL δ (problem i)
        (retainedPaperFrames hQ W ordinaryAxes F aL hWeight.1.1.1.le (problem i)) (q i) neck :=
  finite_paper_breakings_common_neck hQ W ordinaryAxes F aL problem _ q N

end JainFirst.Unconditional.ContinuationCoherentClass
