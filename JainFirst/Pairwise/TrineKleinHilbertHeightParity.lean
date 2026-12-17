module

public import JainFirst.Pairwise.TrineKleinHilbertHeightRegularData
public import JainFirst.Pairwise.TrineHeightFamilyParity
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual regular first-height data with opposite-degree support

The same fixed weight provides regularity, isolated index one, absolute
chord parity, and constant energy and degree on each isolated fibre. The
constructed datum therefore has empty same-degree fibres. No choice of a
regular chart or a second generic parameter is introduced.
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

/-- At one preassigned weight, a residual set of the actual family has
opposite-degree support and constant energy and degree in every isolated
native fibre. The interval precedes both family and parameter. -/
theorem exists_trineKleinHilbertHeight_uniform_residual_parity_energy_degree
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
          (∀ _q : IsolatedStrip input output,
            trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
          (∀ q r : IsolatedStrip input output,
            q.val.energy = r.val.energy ∧
              NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
          ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
            Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineKleinHilbertHeight_uniform_residual_isolated_energy_degree ε hε hπ
  obtain ⟨κ, hκ, hParity⟩ :=
    exists_prescribedHeight_family_uniform_isolated_parity ε hε hπ
  refine ⟨min γ κ, lt_min hγ hκ, fun F δ hδ hδγ ↦ ?_⟩
  filter_upwards [hSelect F δ hδ (hδγ.trans_le (min_le_left _ _))] with a ha
  have hGlobal := hParity (F.data a) (F.height a) (F.roundEnds a) δ hδ
    (hδγ.trans_le (min_le_right _ _)) ha.2.1
  refine ⟨ha.1, ha.2.1, fun input output ↦ ?_⟩
  exact ⟨fun q ↦ nativeHeightIsolated_parity_of_global
    (trineHeightChordDegree ε hε hπ (F.height a)) hGlobal input output q,
    ha.2.2 input output⟩

/-- A concrete symmetric compatible datum has actual regularity and
opposite-degree support at one weight fixed before the parameter. -/
theorem exists_trineKleinHilbertHeight_regularData_with_parity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ δ > (0 : ℝ), ∃ (F : TrineKleinHilbertHeightFamily ε) (a : Λ),
      (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
        (u : Strip (F.data a) input output),
        u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
      TrineHeightIsolatedRegularity (D := F.data a) δ ∧
      ∀ (input output : HamiltonianChord (F.data a)
        (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
        (∀ _q : IsolatedStrip input output,
          trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
            trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
        (∀ q r : IsolatedStrip input output,
          q.val.energy = r.val.energy ∧
            NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
        ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
          Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineKleinHilbertHeight_uniform_residual_parity_energy_degree ε hε hπ
  refine ⟨γ / 2, half_pos hγ, ?_⟩
  obtain ⟨F⟩ := exists_trineKleinHilbertHeightFamily ε hε hπ
  obtain ⟨a, ha⟩ :=
    (dense_of_mem_residual (hSelect F (γ / 2) (half_pos hγ) (half_lt_self hγ))).nonempty
  exact ⟨F, a, ha⟩

end JainFirst.Pairwise.TrineAmbient
