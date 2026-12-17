module

public import JainFirst.Pairwise.TrineHeightSignedIndexAdditivity
public import JainFirst.Pairwise.TrineHeightIndexOneFiniteness
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual index-one compactness below the disc threshold

The actual signed-class index identity, positive indices of regular
nonstationary levels, and conservation of the original signed class
exclude breaking of index-one strips below `2π`. A single weight interval,
chosen before the compatible datum, gives original strip and quotient
subsequential convergence and finiteness of both original isolated-strip
energy sublevels. The native-label conclusion uses the exact original
count carrier and its original energy.

No finite-chain index identity, compactness premise, or energy-gap cutoff
is supplied to the theorems below. Off-center regularity remains an
explicit analytic hypothesis on the datum at that same weight.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- One interval before the datum simultaneously gives original index-one
subsequential convergence and finite isolated energy sublevels for both
original label conventions. Actual signed-class additivity is constructed
at the same weight; it is not a premise. -/
theorem exists_trineHeight_family_uniform_subdisc_compactness
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κδ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κδ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      (
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ},
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 1) →
        ∀ hu : ∀ n, (u n).Nonstationary,
        ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip D input output) (hv : v.Nonstationary),
          StrictMono σ ∧ v.energy ≤ A ∧
          Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
          Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), hu (σ n)⟩)
            atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) ∧
          Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 v.energy)
      ) ∧ (
      ∀ (input output : HamiltonianChord D globalTrine globalEquators) (A : ℝ),
        A < 2 * Real.pi →
          {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite
      ) ∧ (
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) (A : ℝ),
        A < 2 * Real.pi →
          {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite
      ) := by
  obtain ⟨κA, hκA, hAdd⟩ :=
    exists_trineHeight_family_uniform_actual_signedIndex_additivity ε hε hπ
  obtain ⟨κC, hκC, hConvergence⟩ :=
    exists_trineHeight_family_uniform_indexOne_native_convergence_of_index_additivity ε hε hπ
  obtain ⟨κF, hκF, hFinite⟩ :=
    exists_trineHeight_family_uniform_subdisc_isolated_finite_of_index_additivity ε hε hπ
  refine ⟨min κA (min κC κF), lt_min hκA (lt_min hκC hκF), ?_⟩
  intro D hH hRound δ hδ hδκ hSelected
  have hδA : δ < κA := hδκ.trans_le (min_le_left _ _)
  have hδRest : δ < min κC κF := hδκ.trans_le (min_le_right _ _)
  have hδC : δ < κC := hδRest.trans_le (min_le_left _ _)
  have hδF : δ < κF := hδRest.trans_le (min_le_right _ _)
  have hActualAdd := hAdd D hH hRound δ hδ hδA
  have hActualFinite := hFinite D hH hRound δ hδ hδF hSelected hActualAdd
  refine ⟨hConvergence D hH hRound δ hδ hδC hSelected hActualAdd, hActualFinite, ?_⟩
  intro input output A hDisc
  exact NativeTorusWeights.nativeHeightIsolated_energy_sublevel_finite_of_global
    (A := A) (fun x y ↦ hActualFinite x y A hDisc) input output

/-- Actual index-one strips with a common energy bound below `2π` have a
subsequence whose shifted original strips and unshifted original quotient
points converge. The original full energies converge to the limit energy.
No chain-additivity or energy-gap hypothesis is supplied. -/
theorem exists_trineHeight_family_uniform_subdisc_indexOne_convergence
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κδ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κδ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ},
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 1) →
        ∀ hu : ∀ n, (u n).Nonstationary,
        ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip D input output) (hv : v.Nonstationary),
          StrictMono σ ∧ v.energy ≤ A ∧
          Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
          Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), hu (σ n)⟩)
            atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) ∧
          Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 v.energy) := by
  obtain ⟨κδ, hκδ, hAll⟩ :=
    exists_trineHeight_family_uniform_subdisc_compactness ε hε hπ
  exact ⟨κδ, hκδ, fun D hH hRound δ hδ hδκ hSelected ↦
    (hAll D hH hRound δ hδ hδκ hSelected).1⟩

/-- Every original global-label isolated-strip energy sublevel below
`2π` is finite, under actual off-center regularity at one common weight.
No index-additivity, compactness, finiteness, or energy-gap premise occurs. -/
theorem exists_trineHeight_family_uniform_subdisc_isolated_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κδ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κδ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators) (A : ℝ),
        A < 2 * Real.pi →
          {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite := by
  obtain ⟨κδ, hκδ, hAll⟩ :=
    exists_trineHeight_family_uniform_subdisc_compactness ε hε hπ
  exact ⟨κδ, hκδ, fun D hH hRound δ hδ hδκ hSelected ↦
    (hAll D hH hRound δ hδ hδκ hSelected).2.1⟩

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- The same subdisc finiteness holds for the exact original native-label
count carrier, with its original energy and the same regularity hypothesis.
No finite-chain index-additivity premise is supplied. -/
theorem exists_nativeHeight_family_uniform_subdisc_isolated_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κδ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κδ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) (A : ℝ),
        A < 2 * Real.pi →
          {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite := by
  obtain ⟨κδ, hκδ, hAll⟩ :=
    exists_trineHeight_family_uniform_subdisc_compactness ε hε hπ
  exact ⟨κδ, hκδ, fun D hH hRound δ hδ hδκ hSelected ↦
    (hAll D hH hRound δ hδ hδκ hSelected).2.2⟩

end JainFirst.Pairwise.NativeTorusWeights
