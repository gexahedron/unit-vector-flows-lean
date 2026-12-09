module

public import JainFirst.Pairwise.TrineKleinHilbertHeightRegularSelection
public import JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual symmetric regular data at one fixed weight

One common interval accommodates the carrier, Fredholm, index and isolation
theorems. At a fixed weight in this interval, a residual set of the actual
Hilbert family has centered regularity and a single energy and degree in
each isolated native fibre. Baire's theorem selects an actual parameter.
Only whole-fibre finiteness still assumes bounded-energy finiteness.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local notation "Λ" => HilbertParameters

/-- At one preassigned weight, actual residual regularity gives centered
isolated regularity and the energy and degree conclusions on the same
entire native fibres. The interval precedes both family and parameter. -/
theorem exists_trineKleinHilbertHeight_uniform_residual_isolated_energy_degree
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (F : TrineKleinHilbertHeightFamily ε)
      (δ : ℝ), 0 < δ → δ < γ →
      ∀ᶠ a in residual Λ,
        (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
          (u : Strip (F.data a) input output),
          u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
        TrineHeightIsolatedRegularity (D := F.data a) δ ∧
        ∀ (input output : HamiltonianChord (F.data a)
          (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
          (∀ q r : IsolatedStrip input output,
            q.val.energy = r.val.energy ∧
              NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
          ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
            Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineKleinHilbertHeight_uniform_residual_regularStrips ε hε hπ
  obtain ⟨κ₁, hκ₁, hCenter⟩ :=
    exists_prescribedHeight_family_uniform_isolatedRegularity_of_offCenter ε hε hπ
  obtain ⟨κ₂, hκ₂, hEnergy⟩ :=
    NativeTorusWeights.exists_prescribedHeight_family_uniform_nativeIsolated_degree_and_finiteness
      ε hε hπ
  refine ⟨min γ (min κ₁ κ₂), lt_min hγ (lt_min hκ₁ hκ₂), fun F δ hδ hδγ ↦ ?_⟩
  have hδκ₁ : δ < κ₁ :=
    hδγ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδκ₂ : δ < κ₂ :=
    hδγ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [hSelect F δ hδ (hδγ.trans_le (min_le_left _ _))] with a ha
  have hRegular := hCenter (F.data a) (F.height a) (F.roundEnds a) δ hδ hδκ₁
    (fun input output u hu _ ↦ ha input output u hu)
  exact ⟨ha, hRegular, hEnergy (F.data a) (F.height a) (F.roundEnds a) δ hδ hδκ₂ hRegular⟩

/-- An actual symmetric compatible datum is selected from the constructed
family. Its positive weight is fixed before the parameter. No Fredholm,
genericity, joint-centre or isolated-index hypothesis is supplied. -/
theorem exists_trineKleinHilbertHeight_regularData
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ δ > (0 : ℝ), ∃ (F : TrineKleinHilbertHeightFamily ε) (a : Λ),
      (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
        (u : Strip (F.data a) input output),
        u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
      TrineHeightIsolatedRegularity (D := F.data a) δ ∧
      ∀ (input output : HamiltonianChord (F.data a)
        (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
        (∀ q r : IsolatedStrip input output,
          q.val.energy = r.val.energy ∧
            NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
        ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
          Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineKleinHilbertHeight_uniform_residual_isolated_energy_degree ε hε hπ
  refine ⟨γ / 2, half_pos hγ, ?_⟩
  obtain ⟨F⟩ := exists_trineKleinHilbertHeightFamily ε hε hπ
  obtain ⟨a, ha⟩ :=
    (dense_of_mem_residual (hSelect F (γ / 2) (half_pos hγ) (half_lt_self hγ))).nonempty
  exact ⟨F, a, ha⟩

end JainFirst.Pairwise.TrineAmbient
