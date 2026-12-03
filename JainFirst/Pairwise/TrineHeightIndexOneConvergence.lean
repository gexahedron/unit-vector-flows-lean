module

public import JainFirst.Pairwise.TrineHeightSelectedProfileIndices
public import JainFirst.Pairwise.TrineHeightChainIndex
public import JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual index-one convergence from geometric chain additivity

Below the disc threshold, extraction gives a nonempty finite chain of
actual regular nonstationary strips with positive full indices. If the
geometric finite-chain index identity holds, an index-one source sequence
has exactly one level. The original shifted strips and unshifted quotient
points then converge, with the original full energies conserved.

The geometric additivity condition is explicit. This module does not
assert that the condition has been proved for the selected datum.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- With the genuine finite-chain index identity supplied, actual index
one excludes breaking below the disc threshold. There is no energy-gap
cutoff and no compactness, extraction, or convergence premise. The weight
interval precedes the compatible datum. -/
theorem exists_trineHeight_family_uniform_indexOne_native_convergence_of_index_additivity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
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
  obtain ⟨κ, hκ, hExtract⟩ :=
    exists_trineHeight_family_uniform_lowEnergy_profile_indices ε hε hπ
  refine ⟨κ, hκ, ?_⟩
  intro D hH hRound δ hδ hδκ hSelected hAdd input output u A hBound hDisc hOne hu
  obtain ⟨χ, _, hProfiles⟩ := hExtract D hH hRound δ hδ hδκ hSelected
  obtain ⟨N, σ, c, p, T, _, index, hσ, _, _, _, hZ, _, hCert, hIndex, _, _,
      hIndexBudget, hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩ :=
    hProfiles u hBound hDisc hu
  have hIndexSum : (∑ i, index i) = 1 := by
    obtain ⟨n, hn⟩ := hClass.exists
    obtain ⟨T₀, hCert₀, hIndex₀⟩ := hOne (σ n)
    exact (hAdd input output (u (σ n)) T₀ 1 hCert₀ hIndex₀ N
      (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
      T index hCert hIndex hOut hMatch hIn hn).symm
  have hN : N = 0 := by
    rw [hIndexSum] at hIndexBudget
    omega
  subst N
  have hSmallOne : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      radius ≤ |s - c 0 n| → ((u ∘ σ) n).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨radius, hRadius, hTail⟩ := hSmall η hη
    refine ⟨radius, hRadius, ?_⟩
    filter_upwards [hTail] with n hn s hs
    apply hn s
    intro i
    have hi : i = 0 := Fin.ext (by have hi := i.isLt; omega)
    simpa only [hi] using hs
  obtain ⟨τ, v, hv, hτ, hMap, hStrip, hQuotient⟩ :=
    exists_prescribedHeight_singleSelected_tendsto_quotient ε D hH hε hπ
      (p 0) (fun n ↦ hBound (σ n)) (fun n ↦ hu (σ n)) (hZ 0) hSmallOne
  have hEnergyEq : v.energy = (p 0).strip.energy := by
    simp only [Strip.energy, hMap]
  have hSumBound : (∑ i, (p i).strip.energy) ≤ A :=
    le_of_tendsto hEnergy (Eventually.of_forall fun n ↦ hBound (σ n))
  have hLimitBound : v.energy ≤ A := by
    rw [hEnergyEq]
    simpa using hSumBound
  refine ⟨σ ∘ τ, (c 0) ∘ τ, v, hv, hσ.comp hτ, hLimitBound, hStrip, hQuotient, ?_⟩
  have h := hEnergy.comp hτ.tendsto_atTop
  rw [hEnergyEq]
  simpa [Function.comp_def] using h

end JainFirst.Pairwise.TrineAmbient
