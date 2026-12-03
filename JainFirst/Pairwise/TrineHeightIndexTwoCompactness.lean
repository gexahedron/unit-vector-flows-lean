module

public import JainFirst.Pairwise.TrineHeightIndexTwoProfiles
public import JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite
public import JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripOrbitEnergy

/-!
# Original one-level and two-level limits in index two

The actual subdisc extraction has either one level, with convergence in
the original translation quotient, or two nonstationary levels joined at
an actual Hamiltonian chord. In the latter case the two original quotient
points are isolated and belong to the finite total-energy carrier. Both
alternatives retain the complete energy and integral relative class.

The two-level conclusion records the proved local uniform convergence.
It does not assert the additional all-order chart convergence required by
`StripConvergesWithoutBubbles`, or a gluing collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- An actual two-level limit, with the original maps, quotient points,
energy and integral relative class. The first level is adjacent to the
output. All convergence refers to the same original source subsequence. -/
structure TrineHeightTwoLevelLimit {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (A : ℝ) where
  middle : HamiltonianChord D globalTrine globalEquators
  first : Strip D middle output
  second : Strip D input middle
  first_nonstationary : first.Nonstationary
  second_nonstationary : second.Nonstationary
  first_isolated : IsOpen ({stripPoint D middle output ⟨first, first_nonstationary⟩} :
    Set (Floer.StripModuli middle output))
  second_isolated : IsOpen ({stripPoint D input middle ⟨second, second_nonstationary⟩} :
    Set (Floer.StripModuli input middle))
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  first_shift : ℕ → ℝ
  second_shift : ℕ → ℝ
  separated : Tendsto (fun n ↦ second_shift n - first_shift n) atTop atTop
  first_convergence : TendstoLocallyUniformlyOn
    (fun n ↦ ((u (subsequence n)).longitudinalShift (first_shift n)).complexMap)
    first.complexMap atTop complexStrip
  second_convergence : TendstoLocallyUniformlyOn
    (fun n ↦ ((u (subsequence n)).longitudinalShift (second_shift n)).complexMap)
    second.complexMap atTop complexStrip
  energy_limit : Tendsto (fun n ↦ (u (subsequence n)).energy) atTop
    (𝓝 (first.energy + second.energy))
  class_conservation : ∀ᶠ n in atTop,
    (u (subsequence n)).polygonClass = first.polygonClass + second.polygonClass
  energy_bound : first.energy + second.energy ≤ A

/-- The literal original isolated-pair carrier represented by a two-level
limit. No new quotient relation is introduced. -/
def TrineHeightTwoLevelLimit.isolatedPair {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {A : ℝ} (b : TrineHeightTwoLevelLimit u A) :
    TrineBrokenIsolatedPair input output :=
  ⟨b.middle, ⟨stripPoint D b.middle output ⟨b.first, b.first_nonstationary⟩,
    b.first_isolated⟩, ⟨stripPoint D input b.middle ⟨b.second, b.second_nonstationary⟩,
    b.second_isolated⟩⟩

@[simp] theorem TrineHeightTwoLevelLimit.isolatedPair_energy
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {A : ℝ} (b : TrineHeightTwoLevelLimit u A) :
    b.isolatedPair.energy = b.first.energy + b.second.energy := by
  simp only [TrineHeightTwoLevelLimit.isolatedPair, TrineBrokenIsolatedPair.energy,
    NativeInterface.V2.stripPoint, StripModuli.energy_mk]

theorem TrineHeightTwoLevelLimit.isolatedPair_mem_sublevel
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {A : ℝ} (b : TrineHeightTwoLevelLimit u A) :
    b.isolatedPair ∈ {q : TrineBrokenIsolatedPair input output | q.energy ≤ A} :=
  b.energy_bound

private theorem exists_original_isolated_strip_retarget
    {D : StripData trineProductForm}
    {input output input' output' : HamiltonianChord D globalTrine globalEquators}
    (v : Strip D input output) (hv : v.Nonstationary)
    (hIso : IsOpen ({stripPoint D input output ⟨v, hv⟩} :
      Set (Floer.StripModuli input output)))
    (hInput : input = input') (hOutput : output = output') :
    ∃ (w : Strip D input' output') (hw : w.Nonstationary),
      w.map = v.map ∧ w.complexMap = v.complexMap ∧ w.energy = v.energy ∧
      w.polygonClass = v.polygonClass ∧
      IsOpen ({stripPoint D input' output' ⟨w, hw⟩} :
        Set (Floer.StripModuli input' output')) := by
  subst input'
  subst output'
  exact ⟨v, hv, rfl, rfl, rfl, rfl, hIso⟩

/-- The two selected index-one levels determine actual isolated strips
with the original external ends and a single common original chord. -/
theorem TrineHeightIndexedProfileChain.two_level_limit
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {δ A : ℝ}
    (P : TrineHeightIndexedProfileChain u δ A 2) (hTwo : P.extraLevels = 1)
    (hIso : ∀ i, IsOpen ({(stripPoint D (P.profile i).input (P.profile i).output
      ⟨(P.profile i).strip, P.nonstationary i⟩)} :
        Set (Floer.StripModuli (P.profile i).input (P.profile i).output))) :
    Nonempty (TrineHeightTwoLevelLimit u A) := by
  rcases P with ⟨χ, hχ, N, σ, c, p, T, index, hBound, hu, hσ, hBudget,
    hSep, hOrder, hZ, hNon, hCert, hIndex, hPos, hSum, hIndexBudget,
    hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩
  change N = 1 at hTwo
  subst N
  change ∀ i, IsOpen ({(stripPoint D (p i).input (p i).output ⟨(p i).strip, hNon i⟩)} :
    Set (Floer.StripModuli (p i).input (p i).output)) at hIso
  change (p 1).input = input at hIn
  have hMiddle : (p 1).output = (p 0).input := (hMatch 0).symm
  obtain ⟨v₀, hv₀, _, hMap₀, hEnergy₀, hClass₀, hIso₀⟩ :=
    exists_original_isolated_strip_retarget (p 0).strip (hNon 0) (hIso 0) rfl hOut.symm
  obtain ⟨v₁, hv₁, _, hMap₁, hEnergy₁, hClass₁, hIso₁⟩ :=
    exists_original_isolated_strip_retarget (p 1).strip (hNon 1) (hIso 1) hIn hMiddle
  have hELimit : Tendsto (fun n ↦ (u (σ n)).energy) atTop
      (𝓝 (v₀.energy + v₁.energy)) := by
    rw [hEnergy₀, hEnergy₁]
    change Tendsto (fun n ↦ (u (σ n)).energy) atTop
      (𝓝 (∑ i : Fin 2, (p i).strip.energy)) at hEnergy
    simpa only [Fin.sum_univ_two] using hEnergy
  refine ⟨⟨(p 0).input, v₀, v₁, hv₀, hv₁, hIso₀, hIso₁, σ, hσ,
    c 0, c 1, hSep 0 1 (by decide), ?_, ?_, hELimit, ?_, ?_⟩⟩
  · rw [hMap₀]
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    simpa only [hZ 0, Finset.coe_empty, sdiff_empty, Function.comp_def] using
      Metric.tendstoLocallyUniformlyOn_iff.1 (p 0).convergence
  · rw [hMap₁]
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    simpa only [hZ 1, Finset.coe_empty, sdiff_empty, Function.comp_def] using
      Metric.tendstoLocallyUniformlyOn_iff.1 (p 1).convergence
  · rw [hClass₀, hClass₁]
    change ∀ᶠ n in atTop,
      (u (σ n)).polygonClass = ∑ i : Fin 2, (p i).strip.polygonClass at hClass
    simpa only [Fin.sum_univ_two] using hClass
  · exact le_of_tendsto hELimit (Eventually.of_forall fun n ↦ hBound (σ n))

/-- A sole selected level gives an actual same-ended limit in the original
compactified-map and translation-quotient topologies, with full energy
and integral relative-class conservation on the further subsequence. -/
theorem TrineHeightIndexedProfileChain.one_level_limit
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {δ A : ℝ} {m : ℤ}
    (P : TrineHeightIndexedProfileChain u δ A m) (hOne : P.extraLevels = 0) :
    ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip D input output) (hv : v.Nonstationary),
      StrictMono σ ∧
      Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
      Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), P.source_nonstationary (σ n)⟩)
        atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) ∧
      Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 v.energy) ∧
      (∀ᶠ n in atTop, (u (σ n)).polygonClass = v.polygonClass) ∧ v.energy ≤ A := by
  rcases P with ⟨χ, hχ, N, σ, c, p, T, index, hBound, hu, hσ, hBudget,
    hSep, hOrder, hZ, hNon, hCert, hIndex, hPos, hSum, hIndexBudget,
    hSmall, hOut, hMatch, hIn, hEnergy, hClass⟩
  change N = 0 at hOne
  subst N
  have hSmall₀ : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - c 0 n| → (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    refine ⟨R, hR, hTail.mono fun n hn s hs ↦ hn s ?_⟩
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    simpa only [hi] using hs
  obtain ⟨τ, v, hv, hτ, hMap, hStrip, hQuotient⟩ :=
    exists_prescribedHeight_singleSelected_tendsto_quotient ε D hH hε hπ
      (p 0) (fun n ↦ hBound (σ n)) (fun n ↦ hu (σ n)) (hZ 0) hSmall₀
  have hEnergyEq : v.energy = (p 0).strip.energy := by simp only [Strip.energy, hMap]
  have hClassEq : v.polygonClass = (p 0).strip.polygonClass :=
    v.polygonClass_eq_of_map_eq (p 0).strip hMap
  have hELimit : Tendsto (fun n ↦ (u (σ (τ n))).energy) atTop (𝓝 v.energy) := by
    rw [hEnergyEq]
    change Tendsto (fun n ↦ (u (σ n)).energy) atTop
      (𝓝 (∑ i : Fin 1, (p i).strip.energy)) at hEnergy
    simpa only [Fin.sum_univ_one, Function.comp_def] using hEnergy.comp hτ.tendsto_atTop
  refine ⟨σ ∘ τ, c 0 ∘ τ, v, hv, hσ.comp hτ, hStrip, hQuotient, hELimit, ?_, ?_⟩
  · rw [hClassEq]
    change ∀ᶠ n in atTop,
      (u (σ n)).polygonClass = ∑ i : Fin 1, (p i).strip.polygonClass at hClass
    simpa only [Fin.sum_univ_one, Function.comp_def] using hτ.tendsto_atTop.eventually hClass
  · exact le_of_tendsto hELimit (Eventually.of_forall fun n ↦ hBound (σ (τ n)))

/-- Every actual index-two source sequence below the disc threshold has
one of the two original limits. In the broken alternative its isolated
pair lies in a finite original total-energy sublevel. The weight interval
is chosen before the datum and all source sequences. -/
theorem exists_trineHeight_family_uniform_indexTwo_compactness_alternative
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
        (hu : ∀ n, (u n).Nonstationary) →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 2) →
        {b : TrineBrokenIsolatedPair input output | b.energy ≤ A}.Finite ∧
        ((∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip D input output) (hv : v.Nonstationary),
          StrictMono σ ∧
          Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
          Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), hu (σ n)⟩)
            atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) ∧
          Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 v.energy) ∧
          (∀ᶠ n in atTop, (u (σ n)).polygonClass = v.polygonClass) ∧ v.energy ≤ A) ∨
        Nonempty (TrineHeightTwoLevelLimit u A)) := by
  obtain ⟨κP, hκP, hProfiles⟩ :=
    exists_trineHeight_family_uniform_indexTwo_profiles ε hε hπ
  obtain ⟨κF, hκF, hFinite⟩ :=
    exists_trineHeight_family_uniform_subdisc_brokenPairs_finite ε hε hπ
  refine ⟨min κP κF, lt_min hκP hκF, ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u A hBound hDisc hu hIndex
  refine ⟨(hFinite D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
    hSelected).1 input output A hDisc, ?_⟩
  obtain ⟨P, hLength, hIso⟩ := hProfiles D hH hRound δ hδ
    (hδκ.trans_le (min_le_left _ _)) hSelected u hBound hDisc hu hIndex
  have hCases : P.extraLevels = 0 ∨ P.extraLevels = 1 := by omega
  rcases hCases with hOne | hTwo
  · exact Or.inl (P.one_level_limit ε D hH hε hπ hOne)
  · exact Or.inr (P.two_level_limit hTwo (hIso hTwo))

end JainFirst.Pairwise.TrineAmbient
