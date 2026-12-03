module

public import JainFirst.Pairwise.TrineHeightIndexTwoProfiles
public import JainFirst.Pairwise.TrineHeightSelectedConservation
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual index-two accounting for an already selected family

Once the genuine selected profiles have no concentrations, their original
energy and integral relative class are conserved at any energy bound.
The actual signed index identity and positivity then give at most two
levels. In particular this adapter does not impose a strict subdisc bound.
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

/-- Actual selected profiles with empty concentration sets retain their
literal level count and source subsequence. Their positive actual indices
sum to two, and two levels are original isolated quotient points. No
strict energy bound or index-additivity premise is used. -/
theorem exists_trineHeight_family_uniform_selected_indexTwo_chain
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
        (u : ℕ → Strip D input output) {A χ : ℝ} {N : ℕ}
        (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
        (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ),
        0 < χ → (∀ n, (u n).energy ≤ A) → (∀ n, (u n).Nonstationary) →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 2) →
        StrictMono σ → ((N + 1 : ℕ) : ℝ) * χ ≤ A →
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) →
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) →
        (∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) →
        (∀ i, (p i).concentration = ∅) →
        ∃ P : TrineHeightIndexedProfileChain u δ A 2,
          P.extraLevels = N ∧ P.subsequence = σ ∧ P.cost = χ ∧ P.extraLevels ≤ 1 ∧
          (P.extraLevels = 1 → ∀ i,
            IsOpen ({(stripPoint D (P.profile i).input (P.profile i).output
              ⟨(P.profile i).strip, P.nonstationary i⟩)} :
                Set (Floer.StripModuli (P.profile i).input (P.profile i).output))) := by
  classical
  obtain ⟨κP, hκP, hPositive⟩ :=
    exists_trineHeight_family_uniform_positive_cappedIndex ε hε hπ
  obtain ⟨κA, hκA, hAdd⟩ :=
    exists_trineHeight_family_uniform_actual_signedIndex_additivity ε hε hπ
  obtain ⟨κI, hκI, hIsolated⟩ :=
    exists_trineHeight_family_uniform_isolated_of_actualIndex_one ε hε hπ
  refine ⟨min (min κP κA) κI, lt_min (lt_min hκP hκA) hκI, ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u A χ N σ c p hχ hBound hu hm
    hσ hBudget hOrder hOrdered hSmall hZ
  have hδP := hδκ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδA := hδκ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδI := hδκ.trans_le (min_le_right _ _)
  have hNon (i : Fin (N + 1)) :=
    trineSelectedStripProfile_nonstationary_of_concentration_empty (p i) (hZ i)
  obtain ⟨hOut, hMatch, hIn, hEnergy, hClass⟩ :=
    prescribedHeight_selected_finite_endpoints_energy_class ε D hH hε hπ
      (fun n ↦ hBound (σ n)) p hOrder hSmall hZ
  have hLevel (i : Fin (N + 1)) := hPositive D hH hRound δ hδ hδP
    (p i).input (p i).output (p i).strip (hNon i)
    (Classical.choice (hSelected (p i).input (p i).output (p i).strip (hNon i)))
  choose T hCert R index hIndex hPhase hPos using hLevel
  have hSum : (∑ i, index i) = 2 := by
    obtain ⟨n, hn⟩ := hClass.exists
    obtain ⟨T₀, hCert₀, hIndex₀⟩ := hm (σ n)
    exact (hAdd D hH hRound δ hδ hδA input output (u (σ n)) T₀ 2
      hCert₀ hIndex₀ N (fun i ↦ (p i).input) (fun i ↦ (p i).output)
      (fun i ↦ (p i).strip) T index hCert hIndex hOut hMatch hIn hn).symm
  have hIndexBudget : ((N + 1 : ℕ) : ℤ) ≤ 2 := by
    calc
      ((N + 1 : ℕ) : ℤ) = ∑ _i : Fin (N + 1), (1 : ℤ) := by simp
      _ ≤ ∑ i, index i := Finset.sum_le_sum fun i _ ↦ hPos i
      _ = 2 := hSum
  let P : TrineHeightIndexedProfileChain u δ A 2 :=
    ⟨χ, hχ, N, σ, c, p, T, index, hBound, hu, hσ, hBudget, hOrder,
      hOrdered, hZ, hNon, hCert, hIndex, hPos, hSum, hIndexBudget,
      hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩
  refine ⟨P, rfl, rfl, rfl, (by change N ≤ 1; omega), ?_⟩
  intro hTwo i
  apply hIsolated D hH hRound δ hδ hδI (P.profile i).input (P.profile i).output
    (P.profile i).strip (P.nonstationary i) (P.transport i) (P.certified i)
  · simpa only [P.index_one_of_two hTwo i] using P.actualIndex i
  · exact Classical.choice
      (hSelected (P.profile i).input (P.profile i).output (P.profile i).strip (P.nonstationary i))

end JainFirst.Pairwise.TrineAmbient
