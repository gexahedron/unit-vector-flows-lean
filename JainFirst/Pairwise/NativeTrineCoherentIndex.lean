module

public import JainFirst.Pairwise.NativeTrineCoherentClass
public import JainFirst.Pairwise.NativeTrineCoherentIndexCap

/-!
# Actual native index two of the same coherent local-S recoveries

The signed class of the literal recovery of `C` is the sum of its two
original isolated component classes. At the retained initial native index
cap this constructs a full native section at the unchanged positive
weight, with the original physical map, complete outer chords and branes,
and with onto Fredholm derivative of index two.

The common-neck theorem uses exactly the neck supplied by signed class
addition. It does not choose another correction family or require the
coherent correction to satisfy the old pointwise inverse bound. Its sole
cap inequality is retained from the initial selector; the original
packet alone is never used to infer a new weight inequality.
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

namespace TrineCoherentCorrectionFamily

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
  (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
  (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
  (hCap : δ < coherentNativeIndexCap ε hε hπ)
  {hδ : 0 ≤ δ} {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

include hPacket hCap

/-- At any neck where the same recovery has its original component class
sum, its actual full native section has index two at the retained weight.
The energy identity supplies nonstationarity internally. -/
theorem nativeStrip_fullIndexTwo_of_originalLocalPacket_class
    (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations (F.data a))
    (ℓ : ℝ) (hℓ : C.neck ≤ ℓ)
    (hClass : (C.nativeStrip hδ' b ℓ hℓ).polygonClass =
      (A.branches b).left.representative.polygonClass +
        (A.branches b).right.representative.polygonClass) :
    TrineNativeFullIndexTwo (C.nativeStrip hδ' b ℓ hℓ) δ :=
  nativeFullIndexTwo_of_originalLocalPacket_pairClass F a hPacket hCap
    (A.branches b).left (A.branches b).right (C.nativeStrip hδ' b ℓ hℓ) hClass

/-- Eventual actual index two on each branch of the same coherent family,
with no replacement correction and no further weight selection. -/
theorem eventually_nativeStrip_fullIndexTwo_of_originalLocalPacket
    (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations (F.data a)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ hℓ : C.neck ≤ ℓ,
      TrineNativeFullIndexTwo (C.nativeStrip hδ' b ℓ hℓ) δ := by
  filter_upwards [C.eventually_nativeStrip_polygonClass_eq_add hδ' b] with ℓ hClass hℓ
  exact C.nativeStrip_fullIndexTwo_of_originalLocalPacket_class
    F a hPacket hCap hδ' b ℓ hℓ (hClass hℓ)

/-- One common later neck gives the full native Fredholm index two for
every member of the complete original carrier. Finiteness, regularity and
index additivity all come from the same original packet. The threshold is
exactly the one supplied by class addition for the same family. -/
theorem exists_nativeStrip_indexNeck_of_originalLocalPacket (hδ' : 0 < δ) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      TrineNativeFullIndexTwo (C.nativeStrip hδ' b ℓ (hN.trans hℓ)) δ := by
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  obtain ⟨N, hN, hClass⟩ := C.exists_nativeStrip_classNeck hδ'
  refine ⟨N, hN, ?_⟩
  intro b ℓ hℓ
  exact C.nativeStrip_fullIndexTwo_of_originalLocalPacket_class
    F a hPacket hCap hδ' b ℓ (hN.trans hℓ) (hClass b ℓ hℓ)

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
