module
public import JainFirst.Unconditional.FixedContinuationInverse.Gauge
public import JainFirst.Unconditional.MovingEndInverse.Changes
public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.ContinuationCoherentCorrections.PhaseContinuity
public import JainFirst.Unconditional.ContinuationCoherentCorrections.Framed
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract

/-! Restrict the original derivative to the exact kernel and read its inverse back in the retained sources. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance fixBoundFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixBoundJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixBoundJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Unconditional.ContinuationPhysicalPhase
  JainFirst.Unconditional.ContinuationCoherentCorrections
  JainFirst.Unconditional.FixedContinuationInverse

namespace BreakingNeck

variable {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  {T : BreakingFrameFamily incl F D δ lower upper lowerBrane upperBrane input output Y}
  {P₀ : StripData form} {L₀ L₁ : Set M} {x₀ y₀ : HamiltonianChord P₀ L₀ L₁}
  {u : Strip P₀ x₀ y₀} {hδ : 0 ≤ δ} {side : Bool}

set_option quotPrecheck false
local notation "SliceAt" u:max T:max d:max hδ:max => OriginalPhysicalPhaseSlice u
  (fun R : Ici (BreakingFrameFamily.start T) ↦
    (BreakingFrameFamily.frames T R R.property).tube) (breakingShift d) hδ

def InverseAt (p : SliceAt u T side hδ) (B L : ℝ) : Prop :=
  ∃ h : p.neck ≤ L, HasFixedInverse (p.functional ⟨L,h⟩)
    (fderiv ℝ (T.frames L (p.start_le.trans h)).sectionMap 0) B

theorem inverse_mono (p : SliceAt u T side hδ) {B B' L : ℝ} (hb : B ≤ B')
    (h : InverseAt p B L) : InverseAt p B' L := by
  obtain ⟨hl,e,he,hn⟩ := h
  exact ⟨hl,e,he,hn.trans hb⟩

theorem source_inverse {Z W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k : Z →L[ℝ] ℝ} {D₀ : Z →L[ℝ] W} {B : ℝ}
    (h : HasFixedInverse k D₀ B) :
    ∃ Q : W →L[ℝ] Z, D₀.comp Q = ContinuousLinearMap.id ℝ W ∧ Q.range = k.ker ∧ ‖Q‖ ≤ B := by
  obtain ⟨e,he,hB⟩ := h
  refine ⟨k.ker.subtypeL.comp e.symm.toContinuousLinearMap,?_,?_,?_⟩
  · rw [← ContinuousLinearMap.comp_assoc,← he]
    exact ContinuousLinearMap.ext e.apply_symm_apply
  · ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact (e.symm w).property
    · intro hz
      refine ⟨e ⟨z,hz⟩,?_⟩
      exact congrArg Subtype.val (e.symm_apply_apply ⟨z,hz⟩)
  · refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg e.symm.toContinuousLinearMap)
      (fun w ↦ ?_)).trans hB
    exact e.symm.toContinuousLinearMap.le_opNorm w

theorem framed_inverse (p : SliceAt u T side hδ) {B : ℝ} (hB : 0 < B)
    (h : ∀ᶠ L in atTop, InverseAt p B L) :
    Nonempty (FramedSliceInverse T (physicalPhaseExtension p)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop p.neck))
  have hs : T.start ≤ N := p.start_le.trans (hN N le_rfl).2
  have hi (R : Ici N) : HasFixedInverse
      (physicalPhaseExtension p ⟨R.val,hs.trans R.property⟩)
      (fderiv ℝ (T.frames R.val (hs.trans R.property)).sectionMap 0) B := by
    obtain ⟨⟨hl,hh⟩,_⟩ := hN R R.property
    unfold physicalPhaseExtension
    rw [dite_eq_left (show p.neck ≤ (⟨R.val,hs.trans R.property⟩ : Ici T.start).val from hl)]
    exact hh
  choose q hq hr hb using fun R ↦ source_inverse (hi R)
  exact ⟨⟨B,hB,N,hs,q,hq,hr,hb⟩⟩

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
