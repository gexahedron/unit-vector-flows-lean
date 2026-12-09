module

public import JainFirst.Pairwise.NativeTrineCoherentClass

/-!
# Exact total-energy addition for the same coherent local-S recoveries

For the literal first-height Hamiltonian, the original Hamiltonian end
terms cancel at the common middle chord. The original signed integral
class theorem therefore gives exact energy addition for the same native
recovery of each selected zero. This uses the proved class identity from
`NativeTrineCoherentClass`, not a class or energy assumption.

The common threshold restricts the supplied coherent family on its original
whole carrier. The original packet provides finiteness at the unchanged
selected datum and positive weight. No convergence argument substitutes
for conservation of the original total energy.

Blueprint action: `gluing-convergence--trine-coherent-total-energy`.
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

/-- Eventual exact energy addition for each branch of the same coherent
family, obtained from its proved signed integral class addition. -/
theorem eventually_nativeStrip_energy_eq_add (hδ' : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (b : TrineHeightBrokenConfigurations D) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ hℓ : C.neck ≤ ℓ,
      (C.nativeStrip hδ' b ℓ hℓ).energy =
        b.2.2.2.1.val.energy + b.2.2.2.2.val.energy := by
  filter_upwards [C.eventually_nativeStrip_polygonClass_eq_add hδ' b] with ℓ hClass hℓ
  exact (C.regionalZero b ℓ hℓ).energy_eq_add_of_class hδ' ε hε hπ hH (hClass hℓ)

/-- At the same common class threshold, every original coherent recovery
has exactly the sum of the energies of its two original quotient points. -/
theorem exists_nativeStrip_energyNeck [Finite (TrineHeightBrokenConfigurations D)]
    (hδ' : 0 < δ) (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).energy =
        b.2.2.2.1.val.energy + b.2.2.2.2.val.energy := by
  obtain ⟨N, hN, hClass⟩ := C.exists_nativeStrip_classNeck hδ'
  refine ⟨N, hN, ?_⟩
  intro b ℓ hℓ
  exact (C.regionalZero b ℓ (hN.trans hℓ)).energy_eq_add_of_class
    hδ' ε hε hπ hH (hClass b ℓ hℓ)

section Selected

open JainFirst.Pairwise.NativeBaseStage

/-- The actual selected first-height datum supplies its literal
Hamiltonian and the same original packet supplies the complete-carrier
finiteness. No class, energy, finiteness or replacement-datum premise is
added to the original coherent-family data. -/
theorem exists_nativeStrip_energyNeck_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (hδ' : 0 < δ) (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ'.le)
    (C : TrineCoherentCorrectionFamily A hδ'.le Csl) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      (C.nativeStrip hδ' b ℓ (hN.trans hℓ)).energy =
        b.2.2.2.1.val.energy + b.2.2.2.2.val.energy := by
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact C.exists_nativeStrip_energyNeck hδ' ε hε hπ (F.height a)

end Selected

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
