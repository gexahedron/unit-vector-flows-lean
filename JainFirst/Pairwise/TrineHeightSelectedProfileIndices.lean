module

public import JainFirst.Pairwise.TrineHeightLowEnergyProfiles
public import JainFirst.Pairwise.TrineHeightRegularIndexPositive
public import JainFirst.Pairwise.TrineHeightSelectedIndexPhase
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual positive indices on the extracted first-height levels

One interval of weights works before the compatible datum. Every regular
nonstationary strip then has a certified full spatial index together with
its physical capped-phase realization, and that index is positive. Applying
this to the actual profile extraction below the disc threshold retains all
endpoint, energy, relative-class and complementary-mass conclusions on the
same subsequence. No additivity of these indices is assumed or asserted.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- Positive full indices and their literal physical capped phases are
constructed together at the supplied weight. The sole regularity input is
the retained off-center regularity of this actual nonstationary strip. -/
theorem exists_trineHeight_family_uniform_positive_cappedIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary → TrineSpatialOffCenterRegularity u δ →
        ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
          ∃ (R : TrineSpatialHeightModelReadout u T
              (trineHeightEndLabels ε hε hπ hH input output)) (index : ℤ),
            TrineSpatialSectionHasIndex u T δ index ∧
            TrineSpatialCappedPhaseIndexRealization R δ index ∧ 1 ≤ index := by
  obtain ⟨κP, hκP, hPhase⟩ :=
    exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  obtain ⟨κI, hκI, hPositive⟩ :=
    exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter ε hε hπ
  refine ⟨min κP κI, lt_min hκP hκI,
    fun D hH hRound δ hδ hδκ input output u hu r ↦ ?_⟩
  obtain ⟨T, hCert, R, index, hIndex, hCapped⟩ :=
    hPhase D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _)) input output u
  exact ⟨T, hCert, R, index, hIndex, hCapped,
    hPositive D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
      input output u hu r T index hIndex⟩

/-- The extracted nonempty chain has actual positive certified indices
and physical capped-phase realizations at the same fixed weight. The
integer sum bounds the number of retained levels. This is a consequence
of actual extraction and regularity, without an index-additivity premise.
All original mass and conservation statements are retained verbatim. -/
theorem exists_trineHeight_family_uniform_lowEnergy_profile_indices
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ},
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi → (∀ n, (u n).Nonstationary) →
        ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ)
          (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
          (T : ∀ i, StripProductTransport (trineSpatialIndexedMap (p i).strip.map))
          (R : ∀ i, TrineSpatialHeightModelReadout (p i).strip (T i)
            (trineHeightEndLabels ε hε hπ hH (p i).input (p i).output))
          (index : Fin (N + 1) → ℤ),
          StrictMono σ ∧ ((N + 1 : ℕ) : ℝ) * χ ≤ A ∧
          (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
          (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
          (∀ i, (p i).concentration = ∅) ∧ (∀ i, (p i).strip.Nonstationary) ∧
          (∀ i j, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (p i).strip.map) j)
            ((T i).coords j).matrix) ∧
          (∀ i, TrineSpatialSectionHasIndex (p i).strip (T i) δ (index i)) ∧
          (∀ i, TrineSpatialCappedPhaseIndexRealization (R i) δ (index i)) ∧
          (∀ i, 1 ≤ index i) ∧ ((N + 1 : ℕ) : ℤ) ≤ ∑ i, index i ∧
          (∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
            (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) ∧
          output = (p 0).output ∧
          (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
          (p (Fin.last N)).input = input ∧
          Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
          ∀ᶠ n in atTop, (u (σ n)).polygonClass = ∑ i, (p i).strip.polygonClass := by
  classical
  obtain ⟨κ, hκ, hIndices⟩ :=
    exists_trineHeight_family_uniform_positive_cappedIndex ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hSelected ↦ ?_⟩
  obtain ⟨χ, hχ, hExtract⟩ := exists_prescribedHeight_lowEnergy_profile_chain ε D hH hε hπ
  refine ⟨χ, hχ, ?_⟩
  intro input output u A hBound hDisc hu
  obtain ⟨N, σ, c, p, hσ, hBudget, hOrder, hOrdered, hZ, hNon,
      hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩ := hExtract u hBound hDisc hu
  have hLevels (i : Fin (N + 1)) :=
    hIndices D hH hRound δ hδ hδκ (p i).input (p i).output (p i).strip (hNon i)
      (Classical.choice (hSelected (p i).input (p i).output (p i).strip (hNon i)))
  choose T hCert R index hIndex hPhase hPositive using hLevels
  have hIndexBudget : ((N + 1 : ℕ) : ℤ) ≤ ∑ i, index i := by
    calc
      ((N + 1 : ℕ) : ℤ) = ∑ _i : Fin (N + 1), (1 : ℤ) := by simp
      _ ≤ ∑ i, index i := Finset.sum_le_sum fun i _ ↦ hPositive i
  exact ⟨N, σ, c, p, T, R, index, hσ, hBudget, hOrder, hOrdered, hZ, hNon,
    hCert, hIndex, hPhase, hPositive, hIndexBudget,
    hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩

end JainFirst.Pairwise.TrineAmbient
