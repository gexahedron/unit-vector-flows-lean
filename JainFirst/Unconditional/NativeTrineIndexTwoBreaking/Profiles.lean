module

public import JainFirst.Unconditional.NativeTrineCompactnessSelection.Selection
public import JainFirst.Pairwise.TrineHeightSelectedNonempty
public import JainFirst.Pairwise.TrineHeightSelectedConservation

/-!
# Actual index accounting for the retained selected profiles

The original retained packet supplies finite-chain index additivity, and
its retained relative law fixes the energy of every same-ended index-two
sequence. These statements hold at the arbitrary retained weight; no new
cap is selected. The original profiles, translations and subsequence are
parameters of every conclusion below.

The possibly empty `Fin N` output of the selected-family producer is
handled explicitly. An empty family would give uniformly small windows,
contradicting the positive energy gap for the original nonstationary strips.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineIndexTwoBreaking

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise TrineAmbient
open NativeTrineCompactnessSelection NativeBaseStageLimiting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {heightCap externalCap : ℝ}
  (K : RetainedSelection G φ axes ε hε hπ heightCap externalCap)

private theorem packet_additivity :
    TrineSpatialFiniteChainIndexAdditivity (K.family.data K.parameter) K.weight := by
  obtain ⟨_, _, _, _, _, hAdd, _⟩ := K.packet
  exact hAdd

/-- Every certified full native realization has the index recorded by the
same retained local system. Apply the original chain law to one copy of
the very same strip, rather than choosing a new local system or weight. -/
theorem local_index_eq_of_certified
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : Strip (K.family.data K.parameter) input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (m : ℤ)
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    (hIndex : TrineSpatialSectionHasIndex u T K.weight m) :
    K.localSystem.index u = m := by
  have h := packet_additivity K input output u T m hCert hIndex
    0 (fun _ ↦ input) (fun _ ↦ output) (fun _ ↦ u)
    (fun _ ↦ K.localSystem.transport u) (fun _ ↦ K.localSystem.index u)
    (fun _ ↦ K.localSystem.certified u) (fun _ ↦ K.localSystem.hasIndex u)
    rfl (fun i ↦ i.elim0) rfl (by
      change u.polygonClass = ∑ _i : Fin 1, u.polygonClass
      simp only [Fin.sum_univ_one])
  change m = ∑ _i : Fin 1, K.localSystem.index u at h
  simpa only [Fin.sum_univ_one] using h.symm

/-- The retained relative law fixes the original energy of a same-ended
index-two sequence. Its actual full native index also excludes stationary
sources. No energy bound is supplied as a hypothesis. -/
theorem source_energy_and_nonstationarity
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2) :
    (∀ n, (u n).energy = (u 0).energy) ∧ (∀ n, (u n).Nonstationary) := by
  obtain ⟨T₀, hCert₀, hIndex₀⟩ := hSourceIndex 0
  constructor
  · intro n
    obtain ⟨T, hCert, hIndex⟩ := hSourceIndex n
    have h := K.relative input output (u n) T 2 hCert hIndex
      0 (fun _ ↦ input) (fun _ ↦ output) (fun _ ↦ u 0)
      (fun _ ↦ T₀) (fun _ ↦ (2 : ℤ)) (fun _ ↦ hCert₀) (fun _ ↦ hIndex₀)
      rfl (fun i ↦ i.elim0) rfl
    change (u n).energy - (∑ _i : Fin 1, (u 0).energy) =
      Real.pi * ((2 - (∑ _i : Fin 1, (2 : ℤ)) : ℤ) : ℝ) at h
    simp only [Fin.sum_univ_one, sub_self, Int.cast_zero, mul_zero] at h
    exact sub_eq_zero.mp h
  · intro n
    by_contra hn
    obtain ⟨T, hCert, hIndex⟩ := hSourceIndex n
    have hTwo := local_index_eq_of_certified K (u n) T 2 hCert hIndex
    have hZero := K.localSystem.index_zero (u n) hn
    omega

/-- The supplied selected family cannot be empty. This consumes its
complementary-window control directly and never reruns the profile producer. -/
theorem selected_family_nonempty
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η) :
    0 < N := by
  obtain ⟨hSame, hNonstationary⟩ := source_energy_and_nonstationarity K u hSourceIndex
  cases N with
  | zero =>
    have hSmall' : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        ((u ∘ σ) n).longitudinalWindowMass s 2 < η := by
      intro η hη
      obtain ⟨radius, _, hRadius⟩ := hSmall η hη
      filter_upwards [hRadius] with n hn s
      exact hn s (fun i ↦ i.elim0)
    obtain ⟨_, hEnergy, _⟩ := prescribedHeight_small_windows_eventually_stationary
      ε (K.family.data K.parameter) (K.family.height K.parameter) hε hπ
      (u ∘ σ) (fun n ↦ (hSame (σ n)).le) hSmall'
    obtain ⟨κ, hκ, hGap⟩ := exists_prescribedHeight_nonstationary_energy_gap
      ε (K.family.data K.parameter) (K.family.height K.parameter) hε hπ
    obtain ⟨n, hn⟩ := (hEnergy.eventually (gt_mem_nhds hκ)).exists
    exact ((hGap input output (u (σ n)) (hNonstationary (σ n))).not_gt hn).elim
  | succ N => exact Nat.succ_pos N

/-- Exact accounting on the supplied profiles. The index is literally the
one recorded by `K.localSystem` on each filled profile strip. -/
structure ProfileAccounting
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ) : Prop where
  source_energy : ∀ n, (u n).energy = (u 0).energy
  source_nonstationary : ∀ n, (u n).Nonstationary
  nonstationary : ∀ i, (p i).strip.Nonstationary
  output_eq : output = (p 0).output
  matched : ∀ i : Fin N, (p i.castSucc).input = (p i.succ).output
  input_eq : (p (Fin.last N)).input = input
  energy_limit : Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 (∑ i, (p i).strip.energy))
  energy_sum : (∑ i, (p i).strip.energy) = (u 0).energy
  class_conservation : ∀ᶠ n in atTop,
    (u (σ n)).polygonClass = ∑ i, (p i).strip.polygonClass
  index_positive : ∀ i, 1 ≤ K.localSystem.index (p i).strip
  index_sum : (∑ i, K.localSystem.index (p i).strip) = 2
  extraLevels_le_one : N ≤ 1

/-- Original matching and conservation, followed by the packet's actual
finite-chain index law, give at most two of the supplied filled profiles.
Only their original separation, residual control and empty concentration
are needed; neither target convergence nor index addition is assumed. -/
theorem selected_profile_accounting
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    (u : ℕ → Strip (K.family.data K.parameter) input output)
    (hSourceIndex : ∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex (u n) T K.weight 2)
    {N : ℕ} (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ) {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, radius ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η)
    (hZ : ∀ i, (p i).concentration = ∅) :
    ProfileAccounting K u σ c p := by
  obtain ⟨hSame, hSourceNonstationary⟩ :=
    source_energy_and_nonstationarity K u hSourceIndex
  have hNon (i : Fin (N + 1)) :=
    trineSelectedStripProfile_nonstationary_of_concentration_empty (p i) (hZ i)
  obtain ⟨hOut, hMatch, hIn, hEnergy, hClass⟩ :=
    prescribedHeight_selected_finite_endpoints_energy_class
      ε (K.family.data K.parameter) (K.family.height K.parameter) hε hπ
      (fun n ↦ (hSame (σ n)).le) p hOrder hSmall hZ
  have hPositive (i : Fin (N + 1)) : 1 ≤ K.localSystem.index (p i).strip :=
    K.localSystem.index_pos (p i).strip (hNon i)
  have hSum : (∑ i, K.localSystem.index (p i).strip) = 2 := by
    obtain ⟨n, hn⟩ := hClass.exists
    obtain ⟨T, hCert, hIndex⟩ := hSourceIndex (σ n)
    exact (packet_additivity K input output (u (σ n)) T 2 hCert hIndex
      N (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
      (fun i ↦ K.localSystem.transport (p i).strip)
      (fun i ↦ K.localSystem.index (p i).strip)
      (fun i ↦ K.localSystem.certified (p i).strip)
      (fun i ↦ K.localSystem.hasIndex (p i).strip) hOut hMatch hIn hn).symm
  have hIndexBudget : ((N + 1 : ℕ) : ℤ) ≤ 2 := by
    calc
      ((N + 1 : ℕ) : ℤ) = ∑ _i : Fin (N + 1), (1 : ℤ) := by simp
      _ ≤ ∑ i, K.localSystem.index (p i).strip := Finset.sum_le_sum fun i _ ↦ hPositive i
      _ = 2 := hSum
  have hEnergySum : (∑ i, (p i).strip.energy) = (u 0).energy := by
    apply tendsto_nhds_unique hEnergy
    convert (tendsto_const_nhds :
      Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop (𝓝 (u 0).energy)) using 1
    funext n
    exact hSame (σ n)
  exact ⟨hSame, hSourceNonstationary, hNon, hOut, hMatch, hIn,
    hEnergy, hEnergySum, hClass, hPositive, hSum, by omega⟩

variable {K}

/-- With one supplied profile, its retained actual index is two. -/
theorem ProfileAccounting.index_two_of_one
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    {u : ℕ → Strip (K.family.data K.parameter) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ}
    (H : ProfileAccounting K u σ c p) (hOne : N = 0) :
    ∀ i, K.localSystem.index (p i).strip = 2 := by
  subst N
  have hSum : K.localSystem.index (p 0).strip = 2 := by
    have h := H.index_sum
    change (∑ i : Fin 1, K.localSystem.index (p i).strip) = 2 at h
    simpa only [Fin.sum_univ_one] using h
  intro i
  have hi : i = 0 := by
    apply Fin.ext
    have hi_lt := i.isLt
    omega
  rw [hi]
  exact hSum

/-- With two supplied profiles, positivity and the exact sum give index
one for each of those same filled strips. -/
theorem ProfileAccounting.index_one_of_two
    {input output : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators}
    {u : ℕ → Strip (K.family.data K.parameter) input output}
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    {p : ∀ i, TrineSelectedStripProfile (u ∘ σ) (c i) χ}
    (H : ProfileAccounting K u σ c p) (hTwo : N = 1) :
    ∀ i, K.localSystem.index (p i).strip = 1 := by
  subst N
  have hSum : K.localSystem.index (p 0).strip + K.localSystem.index (p 1).strip = 2 := by
    have h := H.index_sum
    change (∑ i : Fin 2, K.localSystem.index (p i).strip) = 2 at h
    simpa only [Fin.sum_univ_two] using h
  have h₀ := H.index_positive 0
  have h₁ := H.index_positive 1
  intro i
  fin_cases i
  · change K.localSystem.index (p 0).strip = 1
    omega
  · change K.localSystem.index (p 1).strip = 1
    omega

end JainFirst.Unconditional.NativeTrineIndexTwoBreaking
