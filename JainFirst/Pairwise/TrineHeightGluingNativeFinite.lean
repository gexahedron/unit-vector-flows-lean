module

public import JainFirst.Pairwise.TrineHeightGluingNativeIndex
public import JainFirst.Pairwise.TrineHeightGluingFiniteClass
public import JainFirst.Pairwise.TrineHeightGluingPropernessFinite
import all JainFirst.Floer.Strip

/-!
# Native index, quotient charts and energy on the whole finite gluing family

One later neck threshold retains every original correction and gives the
native index-two, physical phase and one-dimensional quotient-chart data
for each exact recovered strip. The original component energies add
exactly. Compact escape applies to this same family simultaneously over
all exterior endpoint choices.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Restrict the neck interval while keeping every original packet and
the proved integral class relation. -/
@[expose] def TrineHeightClassGluingFiniteFamilyData.raiseNeck
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate) (T : ℝ) :
    TrineHeightClassGluingFiniteFamilyData D δ rate where
  toTrineHeightRegularGluingFiniteFamilyData :=
    A.toTrineHeightRegularGluingFiniteFamilyData.raiseNeck T
  weight_nonneg := A.weight_nonneg
  class_add := fun b ℓ hℓ ↦ A.class_add b ℓ ((le_max_left _ _).trans hℓ)

/-- All exact recoveries of the retained packets have actual native
phase and quotient-chart data and the exact sum of the original energies.
The structure does not presume existence of a smooth recovery. -/
structure TrineHeightNativeGluingFiniteFamilyData (D : StripData trineProductForm)
    (δ rate : ℝ) extends TrineHeightClassGluingFiniteFamilyData D δ rate where
  native_recovery : ∀ b ℓ (hℓ : neck ≤ ℓ) (g : Strip D b.1 b.2.1),
    g.map = (corrections b ℓ hℓ).physicalMap →
      Nonempty (TrineSpatialGluingNativePhaseData g δ) ∧
      Nonempty (TrineSpatialGluingNativeQuotientData g δ) ∧
      g.energy = b.2.2.2.1.val.energy + b.2.2.2.2.val.energy

/-- The retained finite family and the before-datum native index theorem
supply one common threshold for all actual native recovery conclusions. -/
theorem exists_trineHeightNativeGluingFiniteFamilyData
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightClassGluingFiniteFamilyData D δ rate)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRate : 0 < rate)
    (hNative : ∀ {input middle output : HamiltonianChord D globalTrine globalEquators}
      {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
      (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
      (g : Strip D input output), g.Nonstationary →
      g.polygonClass = L.representative.polygonClass + R.representative.polygonClass →
      Nonempty (TrineSpatialGluingNativePhaseData g δ) ∧
        Nonempty (TrineSpatialGluingNativeQuotientData g δ)) :
    Nonempty (TrineHeightNativeGluingFiniteFamilyData D δ rate) := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).inverse.eventually_recovery_nonstationary A.weight_nonneg hRate
      (K := A.error_constant) (ρ := A.source_radius)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  let Z := A.raiseNeck T
  refine ⟨{
    toTrineHeightClassGluingFiniteFamilyData := Z
    native_recovery := ?_ }⟩
  intro b ℓ hℓ g hg
  have hN := hT ℓ ((le_max_right A.neck T).trans hℓ) b (Z.corrections b ℓ hℓ) g hg
  have hClass := Z.polygonClass_eq_add_of_map_eq b ℓ hℓ g hg
  obtain ⟨hPhase,hQuotient⟩ := hNative (Z.branches b).left (Z.branches b).right g hN hClass
  exact ⟨hPhase,hQuotient,trineHeight_energy_add_original_quotients_of_class
    ε hε hπ hH (Z.branches b).left (Z.branches b).right g hClass⟩

/-- The same native-index family escapes arbitrary compact sets in all
its exterior quotient spaces after one common further threshold. -/
theorem TrineHeightNativeGluingFiniteFamilyData.exists_neck_outside_compacts
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightNativeGluingFiniteFamilyData D δ rate) (hRate : 0 < rate)
    (K : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Set (StripModuli input output)) (hK : ∀ input output, IsCompact (K input output)) :
    ∃ T : ℝ, ∃ hT : A.neck ≤ T, ∀ ℓ (hℓ : T ≤ ℓ),
      ∀ b : TrineHeightBrokenConfigurations D, ∀ g : Strip D b.1 b.2.1,
        g.map = (A.corrections b ℓ (hT.trans hℓ)).physicalMap →
        ∃ hn : g.Nonstationary, stripPoint D b.1 b.2.1 ⟨g,hn⟩ ∉ K b.1 b.2.1 :=
  A.toTrineHeightGluingFiniteFamilyData.exists_neck_recovery_outside_compacts
    A.weight_nonneg hRate K hK

end JainFirst.Pairwise.TrineAmbient
