module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseFinite
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseOriginalSelector
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket

/-! Exact selected local-S endpoint: one original packet, its original
cap and weight, the same finite phase selection used by the blueprint,
and one uniform inverse on every literal two-phase slice. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ENNReal

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Pairwise.NativeBaseStage JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- All conclusions of the original local selector coexist with the
checked physical phase-slice inverse on the exact same finite source
family. No additional upper bound is imposed on the weight. -/
theorem exists_trinePhysicalSliceInverse_on_selectedOriginalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ (δ : ℝ) (hδ : 0 < δ), δ < β ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
          (Φ : ∀ b : TrineHeightBrokenConfigurations (F.data a),
            TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le),
          OriginalLocalPacket ε hε hπ rate δ F a ∧
          (∀ b, A.parameter_neck ≤ (Φ b).neck) ∧
          HasUniformOriginalTrinePhysicalSliceInverse A hδ.le Φ := by
  classical
  obtain ⟨rate,hRate,δ,hδ,hβδ,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,
    hFinite,hNativeFinite,hEnergy,hCross,hDegree,⟨A⟩,hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_sourceGluing_retainingMiddleCap ε hε hπ hβ
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  choose Φ hΦ using exists_trinePhysicalTwoPhaseSlices_on_original_family A hδ.le
  have hPacket : OriginalLocalPacket ε hε hπ rate δ F a :=
    ⟨gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,hNativeFinite,hEnergy,hCross,hDegree,⟨A⟩,hVertex⟩
  have hInv := exists_uniform_trinePhysicalSliceInverse_on_original_family A hδ.le Φ
    ε hε hπ (F.height a) (F.roundEnds a) κG hCap hδG
  exact ⟨rate,hRate,δ,hδ,hβδ,κG,hδG,hCap,F,a,A,Φ,hPacket,hΦ,hInv⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
