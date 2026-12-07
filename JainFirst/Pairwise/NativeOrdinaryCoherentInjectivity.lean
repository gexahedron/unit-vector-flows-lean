module

public import JainFirst.Pairwise.NativeOrdinaryCoherentPhaseEquations
public import JainFirst.Pairwise.NativeOrdinaryPhasePosition
public import JainFirst.Pairwise.NativeOrdinaryPhasePositionConvergence
public import JainFirst.Pairwise.NativeOrdinaryTranslationAlignment

import all JainFirst.Floer.StripTopologyCore

/-!
# Neck injectivity from the original ordinary physical phases

Two equal translated glued maps have close component positions by the
full-exterior estimates and finite-window separation. Each original physical
phase has a unique small root near its original component. The two exact
slice equations consequently determine both the neck and the translation.

This argument works at every ordinary stage, including the empty stage.
It uses the actual corrections of the supplied family in its actual slices;
no new family, phase, weight, frame, zero or recovery is selected. Continuity
of the choice of corrections is not needed for this injectivity implication.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames)
open NativeOrdinaryPhysicalPhaseSlices TrineAmbient.PhysicalPhaseSlices
open NativeOrdinaryPhasePosition

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace PairCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ} {W : RetainedFrames G φ hw u v}
  (C : PairCorrectionFamily W)

/-- On a later ray of the same family, equality after an arbitrary physical
translation determines both the original neck and that translation. -/
theorem exists_physicalMap_neck_injective_of_physicalSlices
    (S : OriginalPairPhysicalPhaseSlices W) (hSlice : C.HasPhysicalSlices S)
    (hu : u.Nonstationary) (hv : v.Nonstationary) :
    ∃ N : ℝ, ∃ hN : C.threshold ≤ N,
      ∀ (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k), ∀ a : ℝ,
        (C.nativeStrip ℓ (hN.trans hℓ)).map =
          compactStripShift a (C.nativeStrip k (hN.trans hk)).map →
        ℓ = k ∧ a = 0 := by
  obtain ⟨εL, hεL, UL, hUL, hCentreL, hUniqueL⟩ :=
    S.exists_left_unique_small_physical_shift
  obtain ⟨εR, hεR, UR, hUR, hCentreR, hUniqueR⟩ :=
    S.exists_right_unique_small_physical_shift
  obtain ⟨NA, hNA, hAlign⟩ := C.exists_native_translation_alignment hu hv hεL hεR
  obtain ⟨NU, hNear⟩ := eventually_atTop.1
    (C.eventually_native_physical_neighbourhoods hUL hCentreL hUR hCentreR)
  let N := max NA (max S.neck NU)
  have hN : C.threshold ≤ N := hNA.trans (le_max_left _ _)
  have hAlignNeck (R : ℝ) (hR : N ≤ R) : NA ≤ R := (le_max_left _ _).trans hR
  have hPhaseNeck (R : ℝ) (hR : N ≤ R) : S.neck ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hNearNeck (R : ℝ) (hR : N ≤ R) : NU ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  refine ⟨N, hN, ?_⟩
  intro ℓ k hℓ hk a hEq
  have hSmall := hAlign ℓ k (hAlignNeck ℓ hℓ) (hAlignNeck k hk) a hEq
  have hNeark := hNear k (hNearNeck k hk) (hN.trans hk)
  let m := (C.nativeStrip k (hN.trans hk)).map
  have hZeros := C.physicalPhase_equations_of_translation S hSlice ℓ
    (hN.trans hℓ) (hPhaseNeck ℓ hℓ) m a hEq
  have hOriginal := C.physicalPhase_equations S hSlice k (hN.trans hk) (hPhaseNeck k hk)
  have hLeftZero : S.left_phase (physicalShift 0 (shiftedPhysicalMap k m)) = 0 := by
    simpa only [physicalShift_zero] using hOriginal.1.2
  have hRightZero : S.right_phase (physicalShift 0 (shiftedPhysicalMap (-k) m)) = 0 := by
    simpa only [physicalShift_zero] using hOriginal.2.2
  have hLeftShift : physicalShift (ℓ - k - a) (shiftedPhysicalMap k m) =
      shiftedPhysicalMap (ℓ - a) m := by
    rw [physicalShift_shiftedPhysicalMap]
    congr 1
    ring
  have hRightShift : physicalShift (-(ℓ - k + a)) (shiftedPhysicalMap (-k) m) =
      shiftedPhysicalMap (-ℓ - a) m := by
    rw [physicalShift_shiftedPhysicalMap]
    congr 1
    ring
  have hLeft : ℓ - k - a = 0 :=
    (hUniqueL (shiftedPhysicalMap k m) hNeark.1).2 (ℓ - k - a) 0 hSmall.1.le
      (by simpa only [abs_zero] using hεL.le)
      (by rw [hLeftShift]; exact hZeros.1.2) hLeftZero
  have hRight : -(ℓ - k + a) = 0 :=
    (hUniqueR (shiftedPhysicalMap (-k) m) hNeark.2).2 (-(ℓ - k + a)) 0
      (by simpa only [abs_neg] using hSmall.2.le)
      (by simpa only [abs_zero] using hεR.le)
      (by rw [hRightShift]; exact hZeros.2.2) hRightZero
  constructor <;> linarith

/-- Every literal native recovery of the same physical maps inherits neck
injectivity in the original translation quotient. The strip and its full
end paths are unchanged. -/
theorem exists_nativeQuotient_neck_injective_of_physicalSlices
    (S : OriginalPairPhysicalPhaseSlices W) (hSlice : C.HasPhysicalSlices S)
    (hu : u.Nonstationary) (hv : v.Nonstationary) :
    ∃ N : ℝ, ∃ hN : C.threshold ≤ N,
      ∀ (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k),
        ∀ (g g' : Strip (P.data stage) input output),
          g.map = (C.nativeStrip ℓ (hN.trans hℓ)).map →
          g'.map = (C.nativeStrip k (hN.trans hk)).map →
          ∀ (hg : g.Nonstationary) (hg' : g'.Nonstationary),
            stripPoint (P.data stage) input output ⟨g, hg⟩ =
              stripPoint (P.data stage) input output ⟨g', hg'⟩ →
            ℓ = k := by
  obtain ⟨N, hN, hInjective⟩ :=
    C.exists_physicalMap_neck_injective_of_physicalSlices S hSlice hu hv
  refine ⟨N, hN, ?_⟩
  intro ℓ k hℓ hk g g' hgMap hg'Map hg hg' hEq
  obtain ⟨a, ha⟩ := Quotient.exact hEq
  have hm : g.map = compactStripShift a g'.map :=
    compactStripMap_ext fun s t ↦
      (ha s t).trans (compactStripShift_finite a g'.map s t).symm
  rw [hgMap, hg'Map] at hm
  exact (hInjective ℓ k hℓ hk a hm).1

end PairCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery
