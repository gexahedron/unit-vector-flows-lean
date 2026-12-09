module

public import JainFirst.Pairwise.TrineHeightSignedIndexAdditivity
public import JainFirst.Pairwise.TrineHeightSelectedProfileIndices
public import JainFirst.Pairwise.TrineHeightIndexOneIsolation
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual index bounds on the selected first-height profiles

The original profile extraction and the proved signed-class index identity
give a nonempty finite chain whose actual positive indices sum to the
source index. In index two there are at most two levels. If there are two,
both have index one and are isolated in the original translation quotient.
The full profile data, energy limit and eventual original class identity
are retained. This does not assert a gluing collar or a smooth compactification.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- A constructed selected profile chain for an original fixed-index sequence.
The profiles are the original filled native profiles, and every stored index
is witnessed by the actual completed spatial derivative at `δ`. -/
structure TrineHeightIndexedProfileChain {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (δ A : ℝ) (m : ℤ) where
  cost : ℝ
  cost_pos : 0 < cost
  extraLevels : ℕ
  subsequence : ℕ → ℕ
  shift : Fin (extraLevels + 1) → ℕ → ℝ
  profile : ∀ i, TrineSelectedStripProfile (u ∘ subsequence) (shift i) cost
  transport : ∀ i, StripProductTransport (trineSpatialIndexedMap (profile i).strip.map)
  index : Fin (extraLevels + 1) → ℤ
  source_bound : ∀ n, (u n).energy ≤ A
  source_nonstationary : ∀ n, (u n).Nonstationary
  strictMono : StrictMono subsequence
  energy_budget : ((extraLevels + 1 : ℕ) : ℝ) * cost ≤ A
  separated : ∀ i j, i < j → Tendsto (fun n ↦ shift j n - shift i n) atTop atTop
  ordered : ∀ᶠ n in atTop, StrictMono (fun i ↦ shift i n)
  concentration_empty : ∀ i, (profile i).concentration = ∅
  nonstationary : ∀ i, (profile i).strip.Nonstationary
  certified : ∀ i j, SphereStripCertifiedTails
    (stripSphereCoordinate (trineSpatialIndexedMap (profile i).strip.map) j)
    ((transport i).coords j).matrix
  actualIndex : ∀ i, TrineSpatialSectionHasIndex (profile i).strip (transport i) δ (index i)
  index_positive : ∀ i, 1 ≤ index i
  index_sum : (∑ i, index i) = m
  index_budget : ((extraLevels + 1 : ℕ) : ℤ) ≤ m
  residual_mass : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
    (∀ i, radius ≤ |s - shift i n|) → (u (subsequence n)).longitudinalWindowMass s 2 < η
  output_eq : output = (profile 0).output
  matched : ∀ i : Fin extraLevels, (profile i.castSucc).input = (profile i.succ).output
  input_eq : (profile (Fin.last extraLevels)).input = input
  energy_limit : Tendsto (fun n ↦ (u (subsequence n)).energy) atTop
    (𝓝 (∑ i, (profile i).strip.energy))
  class_conservation : ∀ᶠ n in atTop,
    (u (subsequence n)).polygonClass = ∑ i, (profile i).strip.polygonClass

/-- Every fixed-index source sequence below the disc threshold has actual
selected levels whose positive integer indices sum to that source index.
The same weight interval precedes the datum and the source index. -/
theorem exists_trineHeight_family_uniform_indexed_profile_chain
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (v : Strip D input output), v.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity v δ)) →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ} (m : ℤ),
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi →
        (∀ n, (u n).Nonstationary) →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ m) →
        Nonempty (TrineHeightIndexedProfileChain u δ A m) := by
  classical
  obtain ⟨κP, hκP, hProfiles⟩ :=
    exists_trineHeight_family_uniform_lowEnergy_profile_indices ε hε hπ
  obtain ⟨κA, hκA, hAdd⟩ :=
    exists_trineHeight_family_uniform_actual_signedIndex_additivity ε hε hπ
  refine ⟨min κP κA, lt_min hκP hκA, ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u A m hBound hDisc hu hm
  have hActualAdd := hAdd D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
  obtain ⟨χ, hχ, hExtract⟩ :=
    hProfiles D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _)) hSelected
  obtain ⟨N, σ, c, p, T, _, index, hσ, hBudget, hOrder, hOrdered, hZ, hNon,
    hCert, hIndex, _, hPositive, hIndexBudget, hSmall, hOut, hMatch, hIn,
    hEnergy, hClass⟩ := hExtract u hBound hDisc hu
  have hSum : (∑ i, index i) = m := by
    obtain ⟨n, hn⟩ := hClass.exists
    obtain ⟨T₀, hCert₀, hIndex₀⟩ := hm (σ n)
    exact (hActualAdd input output (u (σ n)) T₀ m hCert₀ hIndex₀ N
      (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
      T index hCert hIndex hOut hMatch hIn hn).symm
  exact ⟨⟨χ, hχ, N, σ, c, p, T, index, hBound, hu, hσ, hBudget, hOrder,
    hOrdered, hZ, hNon, hCert, hIndex, hPositive, hSum, hSum ▸ hIndexBudget,
    hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩⟩

private theorem index_eq_one_of_two_positive {N : ℕ} (a : Fin (N + 1) → ℤ)
    (hPositive : ∀ i, 1 ≤ a i) (hSum : (∑ i, a i) = 2) (hN : N = 1) :
    ∀ i, a i = 1 := by
  subst N
  have hs : a 0 + a 1 = 2 := by
    change (∑ i : Fin 2, a i) = 2 at hSum
    rwa [Fin.sum_univ_two] at hSum
  have h₀ := hPositive 0
  have h₁ := hPositive 1
  intro i
  fin_cases i
  · change a 0 = 1
    omega
  · change a 1 = 1
    omega

/-- The two genuine levels of an extracted index-two sequence each have
actual index one. -/
theorem TrineHeightIndexedProfileChain.index_one_of_two
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {δ A : ℝ}
    (P : TrineHeightIndexedProfileChain u δ A 2) (hTwo : P.extraLevels = 1) :
    ∀ i, P.index i = 1 :=
  index_eq_one_of_two_positive P.index P.index_positive P.index_sum hTwo

/-- Index-two extraction has at most two actual levels. Every two-level
limit consists of original isolated quotient points, with all profile and
conservation data retained in the same constructed chain. -/
theorem exists_trineHeight_family_uniform_indexTwo_profiles
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (v : Strip D input output), v.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity v δ)) →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ},
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi →
        (∀ n, (u n).Nonstationary) →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 2) →
        ∃ P : TrineHeightIndexedProfileChain u δ A 2,
          P.extraLevels ≤ 1 ∧
          (P.extraLevels = 1 → ∀ i,
            IsOpen ({(stripPoint D (P.profile i).input (P.profile i).output
              ⟨(P.profile i).strip, P.nonstationary i⟩)} :
                Set (Floer.StripModuli (P.profile i).input (P.profile i).output))) := by
  classical
  obtain ⟨κP, hκP, hProfiles⟩ :=
    exists_trineHeight_family_uniform_indexed_profile_chain ε hε hπ
  obtain ⟨κI, hκI, hIsolated⟩ :=
    exists_trineHeight_family_uniform_isolated_of_actualIndex_one ε hε hπ
  refine ⟨min κP κI, lt_min hκP hκI, ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u A hBound hDisc hu hTwo
  obtain ⟨P⟩ := hProfiles D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _))
    hSelected u 2 hBound hDisc hu hTwo
  have hLength : P.extraLevels ≤ 1 := by have h := P.index_budget; omega
  refine ⟨P, hLength, ?_⟩
  intro hTwo i
  apply hIsolated D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
    (P.profile i).input (P.profile i).output (P.profile i).strip (P.nonstationary i)
    (P.transport i) (P.certified i)
  · simpa only [P.index_one_of_two hTwo i] using P.actualIndex i
  · exact Classical.choice
      (hSelected (P.profile i).input (P.profile i).output (P.profile i).strip (P.nonstationary i))

end JainFirst.Pairwise.TrineAmbient
