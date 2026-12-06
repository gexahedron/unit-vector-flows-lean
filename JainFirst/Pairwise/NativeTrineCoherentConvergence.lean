module

public import JainFirst.Pairwise.NativeTrineCoherentRecovery

/-!
# Nonstationarity and physical jets of the same coherent local-S recoveries

Blueprint actions `strip-gluing--trine-coherent-nonstationarity` and
`gluing-convergence--trine-coherent-physical-jets`.

The family `C` is supplied once. Its original exponential correction estimate
provides the decaying envelope of `C.toRegionalFamily`; the native strips below
are definitionally the native strips of that forgetful adapter. Consequently
all convergence statements concern the literal recoveries of the same zeros,
with the original two shifts and the original full component maps.

The complete-carrier theorems use finiteness only to choose a common later
neck. Their selected-datum corollaries derive that finiteness from the same
`OriginalLocalPacket`; they make no new datum, weight, frame or zero selection.
Spatial chart derivatives, including on both closed-strip edges, are treated
at every order. No derivative in the neck parameter or collar is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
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

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineCoherentCorrectionFamily

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- One later neck makes the same recovered zeros nonstationary for every
member of the complete original carrier. Only the neck threshold changes. -/
theorem exists_nonstationaryNeck [Finite (TrineHeightBrokenConfigurations D)]
    (hrate : 0 < rate) (hδ' : 0 < δ) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).Nonstationary :=
  (C.toRegionalFamily hrate).exists_nonstationaryNeck hδ'

/-- Along every cofinal filter, the original opposite translates of the
same native recoveries converge in every spatial chart derivative on compact
windows of the closed strip. No subsequence or new recovery is selected. -/
theorem physicalJets (hrate : 0 < rate) (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, C.neck ≤ length i) :
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap (A.branches b).left.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x
            (stripMap (C.nativeStrip hδ' b (length i) (hNeck i)).map
              (z.1 - length i, z.2))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k
          (extChartAt I₃ x ∘ stripMap (A.branches b).left.representative.map)
          Floer.closedStrip) p S) ∧
    (∀ x (S : Set Point), IsCompact S →
      S ⊆ Floer.closedStrip ∩ (stripMap (A.branches b).right.representative.map) ⁻¹'
        (extChartAt I₃ x).source → ∀ k,
      TendstoUniformlyOn
        (fun i ↦ iteratedFDerivWithin ℝ k
          (fun z : Point ↦ extChartAt I₃ x
            (stripMap (C.nativeStrip hδ' b (length i) (hNeck i)).map
              (z.1 + length i, z.2))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k
          (extChartAt I₃ x ∘ stripMap (A.branches b).right.representative.map)
          Floer.closedStrip) p S) :=
  (C.toRegionalFamily hrate).physicalJets hδ' b length hLength hNeck

/-- A single later neck controls all prescribed left and right compact jet
windows over the complete original carrier. The charts, windows, derivative
orders and positive tolerances may vary with the branch and with the side. -/
theorem exists_uniformJetNeck [Finite (TrineHeightBrokenConfigurations D)]
    (hrate : 0 < rate) (hδ' : 0 < δ)
    (xL xR : TrineHeightBrokenConfigurations D → TrineProduct)
    (SL SR : TrineHeightBrokenConfigurations D → Set Point)
    (hSL : ∀ b, IsCompact (SL b)) (hSR : ∀ b, IsCompact (SR b))
    (hSubL : ∀ b, SL b ⊆ Floer.closedStrip ∩
      (stripMap (A.branches b).left.representative.map) ⁻¹' (extChartAt I₃ (xL b)).source)
    (hSubR : ∀ b, SR b ⊆ Floer.closedStrip ∩
      (stripMap (A.branches b).right.representative.map) ⁻¹' (extChartAt I₃ (xR b)).source)
    (kL kR : TrineHeightBrokenConfigurations D → ℕ)
    (εL εR : TrineHeightBrokenConfigurations D → ℝ)
    (hεL : ∀ b, 0 < εL b) (hεR : ∀ b, 0 < εR b) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (∀ z ∈ SL b, dist
        (iteratedFDerivWithin ℝ (kL b)
          (fun w : Point ↦ extChartAt I₃ (xL b)
            (stripMap (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).map (w.1 - ℓ, w.2)))
          Floer.closedStrip z)
        (iteratedFDerivWithin ℝ (kL b)
          (extChartAt I₃ (xL b) ∘ stripMap (A.branches b).left.representative.map)
          Floer.closedStrip z) < εL b) ∧
      (∀ z ∈ SR b, dist
        (iteratedFDerivWithin ℝ (kR b)
          (fun w : Point ↦ extChartAt I₃ (xR b)
            (stripMap (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).map (w.1 + ℓ, w.2)))
          Floer.closedStrip z)
        (iteratedFDerivWithin ℝ (kR b)
          (extChartAt I₃ (xR b) ∘ stripMap (A.branches b).right.representative.map)
          Floer.closedStrip z) < εR b) :=
  (C.toRegionalFamily hrate).exists_uniformJetNeck hδ'
    xL xR SL SR hSL hSR hSubL hSubR kL kR εL εR hεL hεR

/-! ## The complete carrier of the same selected original packet -/

section Selected

open JainFirst.Pairwise.NativeBaseStage

/-- At the original selected datum, the supplied coherent family has one
nonstationary ray over its complete carrier. Carrier finiteness is derived
from the original packet, without an additional finiteness hypothesis. -/
theorem exists_nativeStrip_nonstationaryNeck_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (hrate : 0 < rate) (hδ' : 0 < δ)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ'.le)
    (C : TrineCoherentCorrectionFamily A hδ'.le Csl) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).Nonstationary := by
  letI : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact C.exists_nonstationaryNeck hrate hδ'

/-- At the original selected datum, the complete carrier has one common
jet threshold for the prescribed estimates. The original packet supplies
finiteness; the same coherent zeros and native strips are retained. -/
theorem exists_uniformJetNeck_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (hrate : 0 < rate) (hδ' : 0 < δ)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ'.le)
    (C : TrineCoherentCorrectionFamily A hδ'.le Csl)
    (xL xR : TrineHeightBrokenConfigurations (F.data a) → TrineProduct)
    (SL SR : TrineHeightBrokenConfigurations (F.data a) → Set Point)
    (hSL : ∀ b, IsCompact (SL b)) (hSR : ∀ b, IsCompact (SR b))
    (hSubL : ∀ b, SL b ⊆ Floer.closedStrip ∩
      (stripMap (A.branches b).left.representative.map) ⁻¹' (extChartAt I₃ (xL b)).source)
    (hSubR : ∀ b, SR b ⊆ Floer.closedStrip ∩
      (stripMap (A.branches b).right.representative.map) ⁻¹' (extChartAt I₃ (xR b)).source)
    (kL kR : TrineHeightBrokenConfigurations (F.data a) → ℕ)
    (εL εR : TrineHeightBrokenConfigurations (F.data a) → ℝ)
    (hεL : ∀ b, 0 < εL b) (hεR : ∀ b, 0 < εR b) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (∀ z ∈ SL b, dist
        (iteratedFDerivWithin ℝ (kL b)
          (fun w : Point ↦ extChartAt I₃ (xL b)
            (stripMap (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).map (w.1 - ℓ, w.2)))
          Floer.closedStrip z)
        (iteratedFDerivWithin ℝ (kL b)
          (extChartAt I₃ (xL b) ∘ stripMap (A.branches b).left.representative.map)
          Floer.closedStrip z) < εL b) ∧
      (∀ z ∈ SR b, dist
        (iteratedFDerivWithin ℝ (kR b)
          (fun w : Point ↦ extChartAt I₃ (xR b)
            (stripMap (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).map (w.1 + ℓ, w.2)))
          Floer.closedStrip z)
        (iteratedFDerivWithin ℝ (kR b)
          (extChartAt I₃ (xR b) ∘ stripMap (A.branches b).right.representative.map)
          Floer.closedStrip z) < εR b) := by
  letI : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact C.exists_uniformJetNeck hrate hδ'
    xL xR SL SR hSL hSR hSubL hSubR kL kR εL εR hεL hεR

end Selected

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
