module

public import JainFirst.Pairwise.NativeTrineCoherentEnergy
public import JainFirst.Pairwise.NativeTrineCoherentIndex
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseCoherentAdapter

/-!
# One original coherent local-S family with class, energy and native index

The common-neck consumer retains a supplied coherent correction family and
the original index-cap proof. Its class, energy and full native section all
refer to the same literal recovered map, at the same later neck.

The existence theorem chooses the positive index cap before the datum and
then calls the original physical sliced-inverse/coherent-family selector
once. It retains every output of that selector, including its middle-gap
cap, the complete original packet and the actual coherent family. There
is no second datum selection, later weight shrink, independent inverse
premise, or assumed class, energy or index identity.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One threshold for all three invariants of the same original coherent
family. The class theorem supplies the threshold; energy and the actual
full section index are then proved at every one of those same recoveries. -/
theorem TrineCoherentCorrectionFamily.exists_commonClassEnergyIndexNeck
    {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hCap : δ < coherentNativeIndexCap ε hε hπ) (hδ : 0 < δ)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (Φ : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le)
    (C : TrineCoherentCorrectionFamily A hδ.le Φ) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (C.nativeStrip hδ b ℓ (hN.trans hℓ)).polygonClass =
        (A.branches b).left.representative.polygonClass +
          (A.branches b).right.representative.polygonClass ∧
      (C.nativeStrip hδ b ℓ (hN.trans hℓ)).energy =
        b.2.2.2.1.val.energy + b.2.2.2.2.val.energy ∧
      TrineNativeFullIndexTwo (C.nativeStrip hδ b ℓ (hN.trans hℓ)) δ := by
  obtain ⟨N, hN, hClass⟩ :=
    TrineCoherentCorrectionFamily.exists_nativeStrip_classNeck_of_originalLocalPacket
      ε hε hπ hδ F a hPacket A Φ C
  refine ⟨N, hN, ?_⟩
  intro b ℓ hℓ
  exact ⟨hClass b ℓ hℓ,
    (C.regionalZero b ℓ (hN.trans hℓ)).energy_eq_add_of_class
      hδ ε hε hπ (F.height a) (hClass b ℓ hℓ),
    C.nativeStrip_fullIndexTwo_of_originalLocalPacket_class
      F a hPacket hCap hδ b ℓ (hN.trans hℓ) (hClass b ℓ hℓ)⟩

/-- A single initial selection constructs the coherent family and all
three original invariants. Both cap inequalities are retained alongside
the same datum, full packet, physical slices and correction family. -/
theorem exists_selectedCoherentTrineClassEnergyIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ (δ : ℝ) (hδ : 0 < δ),
      δ < β ∧ δ < coherentNativeIndexCap ε hε hπ ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
      ∃ (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
        (Φ : ∀ b : TrineHeightBrokenConfigurations (F.data a),
          TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le),
        OriginalLocalPacket ε hε hπ rate δ F a ∧
        (∀ b, A.parameter_neck ≤ (Φ b).neck) ∧
        HasUniformOriginalTrinePhysicalSliceInverse A hδ.le Φ ∧
        ∃ C : TrineCoherentCorrectionFamily A hδ.le Φ,
        ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
          (C.nativeStrip hδ b ℓ (hN.trans hℓ)).polygonClass =
            (A.branches b).left.representative.polygonClass +
              (A.branches b).right.representative.polygonClass ∧
          (C.nativeStrip hδ b ℓ (hN.trans hℓ)).energy =
            b.2.2.2.1.val.energy + b.2.2.2.2.val.energy ∧
          TrineNativeFullIndexTwo (C.nativeStrip hδ b ℓ (hN.trans hℓ)) δ := by
  obtain ⟨rate, hRate, δ, hδ, hSmall, κG, hδG, hMiddle,
      F, a, A, Φ, hPacket, hNeck, hInv, ⟨C⟩⟩ :=
    exists_trineCoherentCorrectionFamily_on_selectedOriginalLocalPacket ε hε hπ
      (lt_min hβ (coherentNativeIndexCap_pos ε hε hπ))
  have hCap : δ < coherentNativeIndexCap ε hε hπ :=
    hSmall.trans_le (min_le_right _ _)
  refine ⟨rate, hRate, δ, hδ, hSmall.trans_le (min_le_left _ _), hCap,
    κG, hδG, hMiddle, F, a, A, Φ, hPacket, hNeck, hInv, C, ?_⟩
  exact C.exists_commonClassEnergyIndexNeck F a hPacket hCap hδ A Φ

end JainFirst.Unconditional.TrineCoherentCorrections
