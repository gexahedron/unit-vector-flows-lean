module

public import JainFirst.Pairwise.TrineKleinHilbertHeightParity
public import JainFirst.Pairwise.TrineHeightStationaryLocal
import all JainFirst.Native.CompatibleCayleyTangentCoordinates
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Round time boundaries and stationary regularity at the selected weight

The actual cutoff freezes the round structure at both time boundaries.
The stationary inverse interval is chosen before the family, so one fixed
weight works for the selected nonstationary data and every stationary
strip. This supplies physical linear regularity; native quotient-chart
coverage remains a separate requirement.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Λ" => HilbertParameters
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineKleinHilbertHeightFamily

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)

/-- The literal coefficient vanishes everywhere outside its prescribed
free region, including the complete time-boundary slices. -/
theorem roundOutsideFree (a : Λ) (q : ℝ × TrineProduct)
    (hq : q ∉ trineHeightFreeRegion F.frozenRadius) :
    (F.data a).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2 := by
  have hCut (p : ℝ × TrineProduct) (hp : p ∉ trineHeightFreeRegion F.frozenRadius) :
      F.cutoff (p.1, trineSpatialInclusion p.2) = 0 :=
    not_ne_iff.mp (fun h ↦ hp ((F.cutoff_free p).mp h))
  have hZero := trineKleinHilbertCoefficient_eq_zero_of_not_mem F.compact F.cutoff
    ((OpenPartialHomeomorph.univBall (0 : Λ) F.parameterRadius) a)
    (ambientAntipode_mem_trineHeightFreeRegion F.frozenRadius)
    (swapLast_mem_trineHeightFreeRegion F.frozenRadius) hCut q hq
  rw [(F.coefficient a q).2, hZero]
  simp only [compatibleCayleyFormula, add_zero, sub_zero, Ring.inverse_one, mul_one]

/-- Both complete time-boundary slices retain the round structure. -/
theorem roundBoundary (a : Λ) (side : Bool) (p : TrineProduct) :
    (F.data a).complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
      (J₀).toEndomorphism p := by
  apply F.roundOutsideFree
  intro h
  have ht := (trineHeightFreeRegion_subset_time F.frozenRadius h).1
  cases side <;> norm_num at ht

end TrineKleinHilbertHeightFamily

/-- One actual symmetric compatible datum has onto nonstationary physical
derivatives and invertible stationary physical derivatives at the same
preassigned weight, together with the whole-fibre parity and energy
conclusions. This does not assert native quotient-chart acceptance. -/
theorem exists_trineKleinHilbertHeight_regularData_with_stationary
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ δ > (0 : ℝ), ∃ (F : TrineKleinHilbertHeightFamily ε) (a : Λ),
      (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
        (u : Strip (F.data a) input output),
        u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
      TrineHeightIsolatedRegularity (D := F.data a) δ ∧
      (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
        (u : Strip (F.data a) input output), ¬u.Nonstationary →
        ∃ c : StripSectionChart (F.data a) input output 4 δ,
          c.SectionRealized (F.data a) input output (B false) (B true) ∧
          0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
          (fderiv ℝ c.sectionMap 0).IsInvertible ∧
          (fderiv ℝ c.sectionMap 0).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0) ∧
      ∀ (input output : HamiltonianChord (F.data a)
        (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
        (∀ _q : IsolatedStrip input output,
          trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
            trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
        (∀ q r : IsolatedStrip input output,
          q.val.energy = r.val.energy ∧
            NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
        ((∀ energyBound : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ energyBound}.Finite) →
          Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSelect⟩ :=
    exists_trineKleinHilbertHeight_uniform_residual_parity_energy_degree ε hε hπ
  obtain ⟨η, hη, hStationary⟩ :=
    exists_trineHeight_uniform_stationaryRegularity_of_locallyRound ε hε hπ
  let δ := min γ η / 2
  have hδ : 0 < δ := half_pos (lt_min hγ hη)
  have hδγ : δ < γ := (half_lt_self (lt_min hγ hη)).trans_le (min_le_left _ _)
  have hδη : δ < η := (half_lt_self (lt_min hγ hη)).trans_le (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  obtain ⟨F⟩ := exists_trineKleinHilbertHeightFamily ε hε hπ
  obtain ⟨a, ha⟩ := (dense_of_mem_residual (hSelect F δ hδ hδγ)).nonempty
  exact ⟨F, a, ha.1, ha.2.1,
    hStationary (F.data a) (F.height a) (F.roundEnds a) δ hδ hδη, ha.2.2⟩

end JainFirst.Pairwise.TrineAmbient
