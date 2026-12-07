module

public import JainFirst.Pairwise.NativeOrdinaryCoherentInjectivity
public import JainFirst.Unconditional.StageGluing.Recovery.GeneralInvariants

import all JainFirst.Floer.StripTopologyCore

/-!
# One injective quotient ray on the complete ordinary carrier

The pairwise theorem is combined over the original finite carrier. Only the
lower bound on the neck increases. The same actual corrections and native
recoveries are retained, including the empty base stage, and their eventual
nonstationarity follows from the existing all-stage recovery theorem.

The hypothesis `HasPhysicalSlices` is the exact original slice membership,
not injectivity, a prescribed readout, or a new coherent-family selection.
The separately constructed coherent family's literal projection is the
intended consumer of this result.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open NativeOrdinaryPhysicalPhaseSlices
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace StageCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  (C : StageCorrectionFamily P hw)
  (S : ∀ b : AllStageBrokenConfigurations G φ P,
    OriginalPairPhysicalPhaseSlices (retainedFrames G φ hw b.left.val b.right.val))

/-- The original all-stage sliced inverse range puts every actual correction
in the same supplied physical slices. The common source threshold only
identifies the domain; it does not select new frames or corrections. -/
theorem hasPhysicalSlices_of_inverse_range
    (T : AllStageTwistedSourceThreshold G φ hw)
    (A : AllStagePhysicalPhaseSlices G φ hw T) (hStart : T.start ≤ C.threshold)
    (hRange : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : C.threshold ≤ R),
      (C.inverse b R hR).range ≤ A.slice b ⟨R, hStart.trans hR⟩) :
    C.HasPhysicalSlices A.member := by
  intro b
  apply (C.toPair b).hasPhysicalSlices_of_inverse_range
  intro R hR
  exact hRange b R hR

/-- One later ray determines the neck and translation for every member of
the complete original finite carrier, with all original witnesses fixed. -/
theorem exists_uniform_physicalMap_neck_injective_of_physicalSlices
    (hSlice : C.HasPhysicalSlices S) (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : C.threshold ≤ N,
      ∀ b (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k), ∀ a : ℝ,
        (C.nativeStrip b ℓ (hN.trans hℓ)).map =
          compactStripShift a (C.nativeStrip b k (hN.trans hk)).map →
        ℓ = k ∧ a = 0 := by
  classical
  letI : Finite (AllStageBrokenConfigurations G φ P) := hFin
  have hPair (b : AllStageBrokenConfigurations G φ P) :=
    (C.toPair b).exists_physicalMap_neck_injective_of_physicalSlices (S b) (hSlice b)
      b.left.property b.right.property
  choose n hn hInjective using hPair
  obtain ⟨T, hT⟩ := (Set.finite_range n).bddAbove
  refine ⟨max C.threshold T, le_max_left _ _, ?_⟩
  intro b ℓ k hℓ hk a hEq
  have hb : n b ≤ T := hT (mem_range_self b)
  exact hInjective b ℓ k (hb.trans ((le_max_right _ _).trans hℓ))
    (hb.trans ((le_max_right _ _).trans hk)) a hEq

/-- The native quotient of the same selected recoveries is injective on
one later common ray. Nonstationarity is proved for those very recoveries. -/
theorem exists_recoveredQuotient_neck_injective_of_physicalSlices
    (hSlice : C.HasPhysicalSlices S) (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : C.threshold ≤ N,
      ∃ hn : ∀ b (R : ℝ) (hR : N ≤ R),
        (C.nativeStrip b R (hN.trans hR)).Nonstationary,
        ∀ b, Function.Injective (fun R : Ici N ↦
          C.quotient b R.val (hN.trans R.property) (hn b R.val R.property)) := by
  obtain ⟨NI, hNI, hInjective⟩ :=
    C.exists_uniform_physicalMap_neck_injective_of_physicalSlices S hSlice hFin
  obtain ⟨NN, hNN, hNonstationary⟩ := C.exists_nonstationaryNeck hFin
  let N := max NI NN
  have hN : C.threshold ≤ N := hNI.trans (le_max_left _ _)
  have hn : ∀ b (R : ℝ) (hR : N ≤ R),
      (C.nativeStrip b R (hN.trans hR)).Nonstationary := by
    intro b R hR
    exact hNonstationary b R ((le_max_right _ _).trans hR)
  refine ⟨N, hN, hn, ?_⟩
  intro b ℓ k hEq
  obtain ⟨a, ha⟩ := Quotient.exact hEq
  have hm : (C.nativeStrip b ℓ.val (hN.trans ℓ.property)).map =
      compactStripShift a (C.nativeStrip b k.val (hN.trans k.property)).map :=
    compactStripMap_ext fun s t ↦ (ha s t).trans
      (compactStripShift_finite a (C.nativeStrip b k.val (hN.trans k.property)).map s t).symm
  apply Subtype.ext
  exact (hInjective b ℓ.val k.val ((le_max_left _ _).trans ℓ.property)
    ((le_max_left _ _).trans k.property) a hm).1

/-- An intrinsic neck readout on the original quotient, calibrated by the
proved injectivity. No readout or calibration identity is an input. -/
theorem exists_calibrated_nativeNeck_readout_of_physicalSlices
    (hSlice : C.HasPhysicalSlices S) (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : C.threshold ≤ N,
      ∃ hn : ∀ b (R : ℝ) (hR : N ≤ R),
        (C.nativeStrip b R (hN.trans hR)).Nonstationary,
        ∃ readout : ∀ b : AllStageBrokenConfigurations G φ P, StripModuli b.input b.output → ℝ,
          ∀ b (R : Ici N),
            readout b (C.quotient b R.val (hN.trans R.property) (hn b R.val R.property)) = R.val := by
  classical
  obtain ⟨N, hN, hn, hInjective⟩ :=
    C.exists_recoveredQuotient_neck_injective_of_physicalSlices S hSlice hFin
  let f (b : AllStageBrokenConfigurations G φ P) (R : Ici N) : StripModuli b.input b.output :=
    C.quotient b R.val (hN.trans R.property) (hn b R.val R.property)
  letI : Nonempty (Ici N) := ⟨⟨N, le_rfl⟩⟩
  refine ⟨N, hN, hn, fun b q ↦ (Function.invFun (f b) q).val, ?_⟩
  intro b R
  exact congrArg Subtype.val (Function.leftInverse_invFun (hInjective b) R)

/-- The complete-carrier finiteness is obtained from the same original
packet and ordinary regularity. Only the producer's literal inverse range
in its already selected phases is needed for the coherent-family consumer. -/
theorem exists_recoveredQuotient_neck_injective_of_originalLocalPacket
    {hε : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hpacket : NativeBaseStage.OriginalLocalPacket εL hε hπ rate δ F aL)
    (hreg : AllStripsRegular G φ P hw)
    (T : AllStageTwistedSourceThreshold G φ hw)
    (A : AllStagePhysicalPhaseSlices G φ hw T) (hStart : T.start ≤ C.threshold)
    (hRange : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : C.threshold ≤ R),
      (C.inverse b R hR).range ≤ A.slice b ⟨R, hStart.trans hR⟩) :
    ∃ N : ℝ, ∃ hN : C.threshold ≤ N,
      ∃ hn : ∀ b (R : ℝ) (hR : N ≤ R),
        (C.nativeStrip b R (hN.trans hR)).Nonstationary,
        ∀ b, Function.Injective (fun R : Ici N ↦
          C.quotient b R.val (hN.trans R.property) (hn b R.val R.property)) := by
  exact C.exists_recoveredQuotient_neck_injective_of_physicalSlices A.member
    (C.hasPhysicalSlices_of_inverse_range T A hStart hRange)
    (JainFirst.Unconditional.StageGluing.BaseCorrection.finite_allStageBrokenConfigurations
      G φ hpacket P hw hreg)

end StageCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery
