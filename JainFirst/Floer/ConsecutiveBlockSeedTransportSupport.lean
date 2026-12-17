module

public import JainFirst.Floer.ConsecutiveBlockSeedPlateaus
public import JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
public import JainFirst.NativeInterface.V2.PolygonCompactEndCore
public import JainFirst.NativeInterface.PolygonWeightedWindow
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-! One compact source region contains the support of all transported arity seeds. -/

public noncomputable section

open Function MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)

theorem blockSeedHamiltonian_zero_on_transported_harmonicChart
    {M : Type} (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (a : B) (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) :
    blockSeedHamiltonian r η ((A).domain a)
      ((A).discTransport a ((((A).referenceRadii.chart i).toFun q))) x = 0 := by
  rw [(A).discTransport_chart a i hq]
  exact blockSeedHamiltonian_zero_on_harmonicChart ((A).domain a) hn r η i hq x

/-- The same compact set works for every admissible moving domain and every seed. -/
theorem exists_harmonicBlockSeed_compact_support :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d₀.val.surface ∧
      ∀ (a : B) (z : ℂ), z ∈ d₀.val.surface → z ∉ K →
        ∀ {M : Type} (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ) (x : M),
          blockSeedHamiltonian r η ((A).domain a) ((A).discTransport a z) x = 0 := by
  obtain ⟨K,hK,hKs,hT⟩ := exists_compact_core_of_stripEnds d₀.val ((A).referenceRadii.chart) 0 le_rfl
  refine ⟨K,hK,hKs,?_⟩
  intro a z hz hzK M r η x
  obtain ⟨i,q,hq,_,he⟩ := hT z hz hzK
  rw [← he]
  exact blockSeedHamiltonian_zero_on_transported_harmonicChart hn d₀ r η a i hq x

/-- The same finite-norm weighted window retains every transported seed covector. -/
theorem exists_harmonicBlockSeed_weightedWindow {S : SobolevData} (hS : S.Valid d₀.val) (p : ℝ≥0∞) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ (range d₀.val.puncture)ᶜ ∧
      MemLp (fun z ↦ S.weight z * χ z) p S.measure ∧
      ∀ (a : B) (z : ℂ), z ∈ d₀.val.surface →
        ∀ {M : Type} (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ) (x : M),
          χ z • blockSeedHamiltonian r η ((A).domain a) ((A).discTransport a z) x =
            blockSeedHamiltonian r η ((A).domain a) ((A).discTransport a z) x := by
  obtain ⟨K,hK,hKs,hOut⟩ := exists_harmonicBlockSeed_compact_support hn d₀
  obtain ⟨χ,hχ,_,hOne,hSupp,hSupp',hLp⟩ := exists_polygonWeightedWindow hS hK hKs p
  refine ⟨χ,hχ,hSupp,hSupp',hLp,?_⟩
  intro a z hz M r η x
  by_cases hzK : z ∈ K
  · have hy : z ∈ χ ⁻¹' ({1} : Set ℝ) := interior_subset (hOne hzK)
    have h : χ z = 1 := mem_singleton_iff.mp hy
    rw [h,one_smul]
  · rw [hOut a z hz hzK r η x,smul_zero]

end JainFirst.NativeInterface.V2
