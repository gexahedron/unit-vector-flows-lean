module

public import JainFirst.Pairwise.MixedStageCompatibleCoreTranslationOrbit
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseOrbit
public import JainFirst.Unconditional.SelectedEndJets.Main
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Unconditional.SelectedEndJets.Interfaces

/-!
# The original ordinary chart's actual weighted translation

UNCOMPILED RESEARCH CANDIDATE. The supplied CompletedPhysicalSection is
never changed. Production all-order end jets at a rate strictly above
the original weight feed the actual translation construction with that
chart's literal frame, tube, bounded background and spatial operator.

The full weighted raw first jet, its physical value slot, nonvanishing
and kernel membership are retained separately. The auxiliary slice
returned by the production construction is discarded; it is not used
to replace the original physical phase.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedEndJets
open JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)

/-- Apply the production translation construction to every literal field
of the given original C. Its independent normalized slice is not retained
as a replacement for any original physical phase. -/
private theorem originalOrdinary_translation_of_ambientEndJets
    {P : Floer.StripData (I := Iₛ) (M := Dart E → UnitSphere)
      (sphereProductForm (Dart E))}
    {stage : Finset E} {i o : mixedStageChord G P stage}
    (axes : Dart E → Vec3) (u : Floer.Strip P i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hu : u.Nonstationary) {rate : ℝ} (hRate : δ < rate)
    (hEnd : AmbientEndJets G P stage i o rate) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
        stripJet δ (fun z ↦ (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z : Point ↦ (v.val z).1) =ᵐ[μ]
        (fun z ↦ Real.exp (δ * |z.1|) •
          (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
            (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 := by
  obtain ⟨v, _slice, hRaw, hNonzero, _hSlice, hKernel⟩ :=
    exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets
      G φ axes u C.frame hH hu hRate (hEnd u)
        C.tube C.compactTube_eq C.background C.domain C.domain_open
        C.background_mem C.background_eq C.principal_smooth C.residual_smooth
  refine ⟨v, hRaw, ?_, hNonzero, hKernel⟩
  filter_upwards [hRaw] with z hz
  have hValue := congrArg (fun j : Fibre × Fibre × Fibre ↦ j.1) hz
  change (v.val z).1 = Real.exp (δ * |z.1|) •
    (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
      (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)) at hValue
  exact hValue

section Member

variable {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes₀ F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ) {stage : Finset E}
  {i o : mixedStageChord G (P.data stage) stage}

include hw in
/-- At every nonempty stage, the original retained StageWeight supplies
the all-order ambient end jets at a rate above the same δ. The physical
translation, full raw jet and kernel conclusion belong to the supplied
original chart, even when its frame differs from a certified reference. -/
theorem exists_originalOrdinary_translation_of_stageWeight
    (hs : stage ≠ ∅) (axes : Dart E → Vec3)
    (u : Floer.Strip (P.data stage) i o)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hu : u.Nonstationary) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
        stripJet δ (fun z ↦ (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z : Point ↦ (v.val z).1) =ᵐ[μ]
        (fun z ↦ Real.exp (δ * |z.1|) •
          (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
            (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 := by
  obtain ⟨rate, _hPositive, hRate, _hChart, hEnd, _hNative⟩ :=
    memberEndJets_of_stageWeight G φ P hw stage hs i o
  exact originalOrdinary_translation_of_ambientEndJets
    G φ axes u C hH hu hRate hEnd

include hw in
/-- The existing original local packet supplies the empty-stage end
jets at its unchanged δ; nonempty stages use the same StageWeight.
This is an explicit retained-data premise, not a new weight selection.
The original physical phase remains wholly unchanged. -/
theorem exists_originalOrdinary_translation_of_originalPacket
    {hε : 0 < ε} {hπ : ε < Real.pi} {localRate : ℝ}
    (hPacket : OriginalLocalPacket ε hε hπ localRate δ F aL)
    (axes : Dart E → Vec3) (u : Floer.Strip (P.data stage) i o)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hu : u.Nonstationary) :
    ∃ v : StripW1p δ C.planes 4,
      (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
        stripJet δ (fun z ↦ (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      (fun z : Point ↦ (v.val z).1) =ᵐ[μ]
        (fun z ↦ Real.exp (δ * |z.1|) •
          (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
            (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
      v ≠ 0 ∧ C.linearization v = 0 := by
  obtain ⟨rate, hRate, hEnd⟩ :=
    NativeOrdinaryStagePhaseSliceInverse.exists_retained_ambientEndJets
      G φ P hw (stage := stage) (i := i) (o := o) hPacket
  exact originalOrdinary_translation_of_ambientEndJets
    G φ axes u C hH hu hRate hEnd

end Member

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
