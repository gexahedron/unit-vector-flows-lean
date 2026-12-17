module

public import JainFirst.Pairwise.NativeTrineCoherentRecovery
public import JainFirst.Pairwise.NativeOrdinaryBrokenBoundaryLocalWeights

/-!
# Signed integral class addition for the same coherent local-S recoveries

The original regional relative-homotopy theorem applies to every state in
the unchanged nonlinear tube. We apply it to the actual selected correction
of `C`, and identify its native recovery through literal equality of the
full compactified map. No inverse-bound comparison, new zero, radius shrink
or assumed class identity is used.

A single later neck works over the complete original carrier. The selected
packet corollary derives carrier finiteness from that same packet; it does
not choose a new datum or weight. This closes the class readout required by
`strip-gluing--trine-coherent-class-addition` for a supplied coherent family.
The separately owned native coefficient adapter is left unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineCoherentCorrectionFamily

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- The original signed integral class of each actual coherent recovery
eventually equals the sum of its two original component classes. The same
selected correction is used for every proof of the neck restriction. -/
theorem eventually_nativeStrip_polygonClass_eq_add (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ hℓ : C.neck ≤ ℓ,
      (C.nativeStrip hδ' b ℓ hℓ).polygonClass =
        (A.branches b).left.representative.polygonClass +
          (A.branches b).right.representative.polygonClass := by
  filter_upwards [JainFirst.Pairwise.NativeOrdinaryLocalWeights.eventually_regionalClass_eq_add
    (A.branches b).splice (A.branches b).inverse hδ] with ℓ hClass hℓ
  exact (JainFirst.Pairwise.NativeOrdinaryLocalWeights.recoveryClass_eq_regionalClass
    (A.branches b).inverse hδ (C.regionalZero b ℓ hℓ).tube_data
    (C.regionalZero b ℓ hℓ).correction (C.regionalZero b ℓ hℓ).correction_region
    (C.nativeStrip hδ' b ℓ hℓ) rfl).trans
      (hClass (C.regionalZero b ℓ hℓ).tube_data
        (C.regionalZero b ℓ hℓ).correction (C.regionalZero b ℓ hℓ).correction_region)

/-- One common later neck gives signed integral class addition for the
unchanged family over the complete original broken-pair carrier. -/
theorem exists_nativeStrip_classNeck [Finite (TrineHeightBrokenConfigurations D)]
    (hδ' : 0 < δ) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).polygonClass =
        (A.branches b).left.representative.polygonClass +
          (A.branches b).right.representative.polygonClass := by
  have hEach := C.eventually_nativeStrip_polygonClass_eq_add hδ'
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  refine ⟨max C.neck T, le_max_left _ _, ?_⟩
  intro b ℓ hℓ
  exact hT ℓ ((le_max_right _ _).trans hℓ) b ((le_max_left _ _).trans hℓ)

section Selected

open JainFirst.Pairwise.NativeBaseStage

/-- The same original local packet supplies the finiteness used in the
common-neck class theorem. Its datum, weight and the supplied coherent
family stay fixed; no additional finiteness premise or selector is used. -/
theorem exists_nativeStrip_classNeck_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (hδ' : 0 < δ) (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ'.le)
    (C : TrineCoherentCorrectionFamily A hδ'.le Csl) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).polygonClass =
        (A.branches b).left.representative.polygonClass +
          (A.branches b).right.representative.polygonClass := by
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact C.exists_nativeStrip_classNeck hδ'

end Selected

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
