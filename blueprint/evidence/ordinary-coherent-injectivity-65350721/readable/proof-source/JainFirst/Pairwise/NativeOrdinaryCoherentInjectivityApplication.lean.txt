module

public import JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityFamily
public import JainFirst.Unconditional.StageCoherentCorrections.General

/-!
# Neck injectivity of the actual coherent ordinary correction family

The producer's literal general-family projection has the original physical
slices: its actual inverse ranges are those slices. The complete-carrier
injectivity theorem therefore applies to the same supplied coherent family,
with finiteness obtained from its original local packet and regularity.

Only the lower neck threshold increases. The source threshold, physical
slices, retained frames, inverses, corrections and native recoveries stay
fixed, including at the empty base stage.
-/

@[expose] public noncomputable section

open Set
open scoped ENNReal

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Pairwise JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace StageCoherentCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw}
  {C : AllStagePhysicalPhaseSlices G φ hw S}
  (K : StageCoherentCorrectionFamily S C)

/-- The actual corrections of the supplied coherent family lie in its
original physical slices, by the producer's actual inverse-range theorem. -/
theorem hasPhysicalSlices : K.toGeneral.HasPhysicalSlices C.member :=
  K.toGeneral.hasPhysicalSlices_of_inverse_range S C
    K.start_le_toGeneral_threshold K.range_inverse_le_slice

/-- On one later common ray, the native translation quotient of the same
coherent family determines the neck length for every original broken
configuration. Nonstationarity is proved for those very recoveries, and
complete-carrier finiteness follows from the same original packet. -/
theorem exists_recoveredQuotient_neck_injective {rate : ℝ}
    (hpacket : NativeBaseStage.OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) :
    ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
      ∃ hn : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        (K.toGeneral.nativeStrip b R (hN.trans hR)).Nonstationary,
        ∀ b, Function.Injective (fun R : Ici N ↦
          K.toGeneral.quotient b R.val (hN.trans R.property) (hn b R.val R.property)) := by
  exact K.toGeneral.exists_recoveredQuotient_neck_injective_of_originalLocalPacket
    hpacket hreg S C K.start_le_toGeneral_threshold K.range_inverse_le_slice

/-- The same injective native quotient ray can start beyond any prescribed
neck, including a threshold selected by another application of this family.
Only the domain is restricted; every correction and recovery remains fixed. -/
theorem exists_recoveredQuotient_neck_injective_above (N₀ : ℝ) {rate : ℝ}
    (hpacket : NativeBaseStage.OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) :
    ∃ N : ℝ, N₀ ≤ N ∧ ∃ hN : K.toGeneral.threshold ≤ N,
      ∃ hn : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        (K.toGeneral.nativeStrip b R (hN.trans hR)).Nonstationary,
        ∀ b, Function.Injective (fun R : Ici N ↦
          K.toGeneral.quotient b R.val (hN.trans R.property) (hn b R.val R.property)) := by
  obtain ⟨N, hN, hn, hInjective⟩ :=
    K.exists_recoveredQuotient_neck_injective hpacket hreg
  let M := max N N₀
  have hNM : N ≤ M := le_max_left _ _
  have hM : K.toGeneral.threshold ≤ M := hN.trans hNM
  have hnM : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : M ≤ R),
      (K.toGeneral.nativeStrip b R (hM.trans hR)).Nonstationary := by
    intro b R hR
    exact hn b R (hNM.trans hR)
  refine ⟨M, le_max_right _ _, hM, hnM, ?_⟩
  intro b R R' hEq
  apply Subtype.ext
  have hNeck : (⟨R.val, hNM.trans R.property⟩ : Ici N) =
      ⟨R'.val, hNM.trans R'.property⟩ := hInjective b hEq
  exact congrArg (fun r : Ici N ↦ r.val) hNeck

end StageCoherentCorrectionFamily

end JainFirst.Unconditional.StageCoherentCorrections
