module

public import JainFirst.Pairwise.NativeSelectedStageChainFredholmConstruction
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmTelescoping
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryNative
public import JainFirst.Pairwise.NativeSelectedStageChainEnergy
import all JainFirst.NativeInterface.V2.Application

/-!
# Actual retained Fredholm additivity across a matched proper-stage chain

For the same ordinary-stage member and its unchanged retained weight, the
original selected-section index minus the sum of the actual profile indices is
the genuine closed determinant Maslov of the original source-minus-chain class.
The proof constructs shared full-chord endpoint models, absolute weighted index
readouts, coherent physical determinant frames and native Thom lifts, then
cancels the chordwise modal terms. No index-additivity, class-conservation,
energy-conservation or gluing provider is assumed. Stationary levels are allowed.

The derivative of the literal retained nonlinear chart has the same statement.
Combining the independently constructed physical energy formula gives the exact
energy deficit in these original retained indices.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Matrix Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageChainFredholm

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection
open NativeSelectedStageChain NativeSelectedStageChainMaslovGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E

local instance retainedChainIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem heightStage_of_retained_chord
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    (i : mixedStageChord G (family.data stage) stage) : HeightStage G stage := by
  refine ⟨hs, ?_⟩
  rintro ⟨rfl, hd⟩
  exact (@IsEmpty.false _ (hw.2.2 hd) i).elim

/-- The actual original retained Fredholm indices satisfy the full cross-ended
chain identity. The Maslov carrier is the literal source minus the actual chain
with its original complete exterior and adjacent Hamiltonian chords. -/
theorem selectedSection_index_sub_sum_eq_maslov
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (family.data stage) stage}
    (source : Strip (family.data stage) input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → mixedStageChord G (family.data stage) stage)
    (u : ∀ i, Strip (family.data stage) (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    (selectedSection G φ family hw hs source).linearization.index -
      ∑ i, (selectedSection G φ family hw hs (u i)).linearization.index =
      mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn) := by
  classical
  have hHeight := heightStage_of_retained_chord G φ family hw hs input
  obtain ⟨edge, _⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  let : Nonempty E := ⟨edge⟩
  let : Nonempty (Dart E) := inferInstance
  have hH : (family.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian :=
    family.height stage hHeight
  obtain ⟨q, R, hIndex, hCoherent⟩ := exists_retainedReadouts G φ family hw hHeight
  have hCert (i o : mixedStageChord G (family.data stage) stage)
      (w : Strip (family.data stage) i o) :
      ∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened axes) j)
        ((selectedSection G φ family hw hs w).frame.coords j).matrix := by
    apply (selectedSection G φ family hw hs w).frame.certifiedTails_of_constantEnds
      (fun d ↦ (if d then i else o).val chordStart)
    exact mixedStageRelativeStraightenedEnds G axes w hH
  have hGeom := nativeClosedMaslov_eq_readoutAngle G φ axes source inputs outputs u hOut hMatch hIn
    (selectedSection G φ family hw hs source).frame
    (fun i ↦ (selectedSection G φ family hw hs (u i)).frame)
    (R input output source) (fun i ↦ R (inputs i) (outputs i) (u i))
    hH (hCert input output source) (fun i ↦ hCert (inputs i) (outputs i) (u i))
    (hCoherent input output source (inputs 0) (outputs 0) (u 0) false false hOut)
    (fun i ↦ hCoherent (inputs i.castSucc) (outputs i.castSucc) (u i.castSucc)
      (inputs i.succ) (outputs i.succ) (u i.succ) true false (hMatch i))
    (hCoherent input output source (inputs (Fin.last N)) (outputs (Fin.last N))
      (u (Fin.last N)) true true hIn.symm)
  have hTel := indexAngle_defect_of_matched_endCorrections inputs outputs hOut hMatch hIn
    (2 * Real.pi) (selectedSection G φ family hw hs source).linearization.index
    (fun i ↦ (selectedSection G φ family hw hs (u i)).linearization.index)
    (R input output source).angle (fun i ↦ (R (inputs i) (outputs i) (u i)).angle)
    (chordCorrection q)
    (prescribedIndexAngle_eq_correction q input output _ _ (hIndex input output source))
    (fun i ↦ prescribedIndexAngle_eq_correction q (inputs i) (outputs i) _ _
      (hIndex (inputs i) (outputs i) (u i)))
  have hReal := mul_right_cancel₀ (ne_of_gt (show (0 : ℝ) < 2 * Real.pi by positivity))
    (hTel.trans hGeom.symm)
  exact_mod_cast hReal

/-- The same identity for the derivative of the actual retained nonlinear chart,
using its own `HasFDerivAt` witness rather than chart-index invariance. -/
theorem chart_index_sub_sum_eq_maslov
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (family.data stage) stage}
    (source : Strip (family.data stage) input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → mixedStageChord G (family.data stage) stage)
    (u : ∀ i, Strip (family.data stage) (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    (fderiv ℝ (selectedSection G φ family hw hs source).chart.sectionMap 0).index -
      ∑ i, (fderiv ℝ (selectedSection G φ family hw hs (u i)).chart.sectionMap 0).index =
      mixedStageClosedDeterminantMaslov G φ
        (stageClosedDifference G source inputs outputs u hOut hMatch hIn) := by
  have hD (i o : mixedStageChord G (family.data stage) stage)
      (w : Strip (family.data stage) i o) :
      fderiv ℝ (selectedSection G φ family hw hs w).chart.sectionMap 0 =
        (selectedSection G φ family hw hs w).linearization :=
    (selectedSection G φ family hw hs w).hasFDerivAt.fderiv
  simp_rw [hD]
  exact selectedSection_index_sub_sum_eq_maslov G φ family hw hs source inputs outputs u hOut hMatch hIn

/-- The actual physical energy deficit is pi times the original retained
Fredholm index deficit, for these same full matched strip witnesses. -/
theorem energy_sub_sum_eq_pi_mul_selectedSection_index_defect
    {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (family.data stage) stage}
    (source : Strip (family.data stage) input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → mixedStageChord G (family.data stage) stage)
    (u : ∀ i, Strip (family.data stage) (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    source.energy - ∑ i, (u i).energy = Real.pi *
      (((selectedSection G φ family hw hs source).linearization.index -
        ∑ i, (selectedSection G φ family hw hs (u i)).linearization.index : ℤ) : ℝ) := by
  have hHeight := heightStage_of_retained_chord G φ family hw hs input
  have hnd := genericHeightAxes_nondegenerate G φ family.axes_generic
  have hEnergy := energy_sub_eq_pi_mul_closedMaslov G φ source inputs outputs u hOut hMatch hIn
    (mixedStageCompatibleCore_nondegenerate G φ axes (family.height stage hHeight) stage (hnd stage))
  rw [← selectedSection_index_sub_sum_eq_maslov G φ family hw hs source inputs outputs u hOut hMatch hIn]
    at hEnergy
  exact hEnergy

end JainFirst.Pairwise.NativeSelectedStageChainFredholm
