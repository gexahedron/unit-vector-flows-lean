module

public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
public import JainFirst.Pairwise.TrineHeightChainEnergy
public import JainFirst.Floer.StripOrbitEnergy

/-!
# Original energy of regional local-trine recoveries

The original Hamiltonian end integrals cancel when the original integral
class is the sum of the two retained components. This gives exact energy
addition for the native strip already recovered from the regional zero,
and energy convergence for any supplied family with eventual class addition.
The class identity remains an explicit input owned by the class/weight lane;
this module neither constructs it nor assumes any energy identity.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

/-- Original class addition gives exact original quotient-energy addition
for this same regional zero's constructed native strip. -/
theorem TrineRegionalZeroData.energy_eq_add_of_class {ℓ : ℝ}
    (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hClass : (C.nativeStrip hδ).polygonClass =
      L.representative.polygonClass + R.representative.polygonClass) :
    (C.nativeStrip hδ).energy = q₀.val.energy + q₁.val.energy := by
  obtain ⟨oi, bi, hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
  obtain ⟨om, bm, hm⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ middle
  obtain ⟨oo, bo, ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
  have hg := trineNativeClassArea_eq_energy_sub_hamiltonian (C.nativeStrip hδ) ho hi
  have hL := trineNativeClassArea_eq_energy_sub_hamiltonian L.representative ho hm
  have hR := trineNativeClassArea_eq_energy_sub_hamiltonian R.representative hm hi
  rw [hClass, map_add, hL, hR] at hg
  rw [← L.energy, ← R.energy]
  linarith

/-- Eventual class addition for the same supplied regional zeros gives
energy convergence along any indexing filter. No neck choice, subsequence,
new recovery or inverse-bound comparison is made by this consumer. -/
theorem trineRegionalFamily_tendsto_energy_of_eventually_class
    {ι : Type*} {p : Filter ι} (length : ι → ℝ)
    (C : ∀ i, TrineRegionalZeroData L R ψ B I (length i)) (hδ : 0 < δ)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hClass : ∀ᶠ i in p, ((C i).nativeStrip hδ).polygonClass =
      L.representative.polygonClass + R.representative.polygonClass) :
    Tendsto (fun i ↦ ((C i).nativeStrip hδ).energy) p
      (𝓝 (q₀.val.energy + q₁.val.energy)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hClass] with i hi
  exact ((C i).energy_eq_add_of_class hδ ε hε hπ hH hi).symm

end JainFirst.Pairwise.TrineAmbient
