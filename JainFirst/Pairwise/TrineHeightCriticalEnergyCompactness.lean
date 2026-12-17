module

public import JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy
public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessBudget
public import JainFirst.Pairwise.TrineHeightRelativeChainIndex
public import JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected
public import JainFirst.Pairwise.TrineHeightIndexTwoCompactnessSmooth
import all JainFirst.Floer.BrokenStrips
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual index-two limits at arbitrary energy

The relative energy-index identity fixes the energy of every original
fixed-ended index-two sequence. Its actual selected profiles either have
no concentration, and define an original smooth broken strip with one or
two levels, or consist of one stationary profile with exactly one boundary
concentration point. The latter case forces equal original endpoints and
source energy `2π`.

The broken alternative retains all-order convergence, full energy and
integral relative class. The concentration alternative retains the actual
selected profile and source sequence. No gluing chart, disc classification
or recursive bubble tree is asserted.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual concentration alternative at the first disc threshold.
The selected profile retains its original maps, local convergence and
concentration mass; its strip is the stationary original chord. -/
structure TrineHeightCriticalBoundaryProfile {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) where
  cost : ℝ
  cost_pos : 0 < cost
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  shift : ℕ → ℝ
  profile : TrineSelectedStripProfile (u ∘ subsequence) shift cost
  point : ℂ
  boundary : point.im = 0 ∨ point.im = 1
  concentration_eq : profile.concentration = {point}
  input_eq : profile.input = input
  output_eq : profile.output = output
  energy_zero : profile.strip.energy = 0
  stationary : StationaryStrip D profile.strip
  source_ends : input = output
  source_energy : ∀ n, (u n).energy = 2 * Real.pi
  residual_mass : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
    radius ≤ |s - shift n| → (u (subsequence n)).longitudinalWindowMass s 2 < η

/-- Actual fixed-ended index-two sequences have either original smooth
breaking with one or two levels or the single stationary boundary-point
configuration. The weight precedes the datum; source energy bounds,
nonstationarity, class conservation and energy accounting are all proved.
The only regularity input concerns the original nonstationary operators. -/
theorem exists_trineHeight_family_uniform_indexTwo_concentration_alternative
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (v : Strip D input output), v.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity v δ)) →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output),
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 2) →
        (∀ n, (u n).energy = (u 0).energy) ∧ (∀ n, (u n).Nonstationary) ∧
        ((∃ (σ : ℕ → ℕ) (b : BrokenStrip input output),
          StrictMono σ ∧ StripConvergesWithoutBubbles (u ∘ σ) b ∧
          1 ≤ b.length ∧ b.length ≤ 2 ∧ b.energy = (u 0).energy ∧
          (b.length = 2 → ∀ i,
            IsOpen ({(stripPoint D (b.chord i.succ) (b.chord i.castSucc)
              ⟨b.level i, b.nonstationary i⟩)} :
                Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc))))) ∨
          Nonempty (TrineHeightCriticalBoundaryProfile u)) := by
  classical
  obtain ⟨κR, hκR, hRelative⟩ :=
    exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ
  obtain ⟨κZ, hκZ, hZero⟩ :=
    exists_trineHeight_family_uniform_stationary_index_zero ε hε hπ
  obtain ⟨κF, hκF, hNative⟩ :=
    exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  obtain ⟨κP, hκP, hPositive⟩ :=
    exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter ε hε hπ
  obtain ⟨κC, hκC, hChain⟩ :=
    exists_trineHeight_family_uniform_selected_indexTwo_chain ε hε hπ
  refine ⟨min κR (min κZ (min κF (min κP κC))),
    lt_min hκR (lt_min hκZ (lt_min hκF (lt_min hκP hκC))), ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u hSourceIndex
  have hδR := hδκ.trans_le (min_le_left _ _)
  have hδRest := hδκ.trans_le (min_le_right _ _)
  have hδZ := hδRest.trans_le (min_le_left _ _)
  have hδRest' := hδRest.trans_le (min_le_right _ _)
  have hδF := hδRest'.trans_le (min_le_left _ _)
  have hδRest'' := hδRest'.trans_le (min_le_right _ _)
  have hδP := hδRest''.trans_le (min_le_left _ _)
  have hδC := hδRest''.trans_le (min_le_right _ _)
  obtain ⟨T₀, hCert₀, hIndex₀⟩ := hSourceIndex 0
  have hSame (n : ℕ) : (u n).energy = (u 0).energy := by
    obtain ⟨T, hCert, hIndex⟩ := hSourceIndex n
    have h := hRelative D hH hRound δ hδ hδR input output (u n) T 2 hCert hIndex
      0 (fun _ ↦ input) (fun _ ↦ output) (fun _ ↦ u 0) (fun _ ↦ T₀) (fun _ ↦ 2)
      (fun _ ↦ hCert₀) (fun _ ↦ hIndex₀) rfl (fun i ↦ i.elim0) rfl
    change (u n).energy - (∑ _i : Fin 1, (u 0).energy) =
      Real.pi * ((2 - (∑ _i : Fin 1, (2 : ℤ)) : ℤ) : ℝ) at h
    simp only [Fin.sum_univ_one, sub_self, Int.cast_zero, mul_zero] at h
    exact sub_eq_zero.mp h
  have hSourceNonstationary (n : ℕ) : (u n).Nonstationary := by
    by_contra hn
    obtain ⟨T, hCert, hIndex⟩ := hSourceIndex n
    have h := hZero D hH hRound δ hδ hδZ input output (u n) T hCert 2 hIndex hn
    omega
  have hBound (n : ℕ) : (u n).energy ≤ (u 0).energy := (hSame n).le
  obtain ⟨χ, hχ, hExtract⟩ :=
    exists_prescribedHeight_profile_chain_with_concentration ε D hH hε hπ
  obtain ⟨N, σ, c, p, hσ, hCount, hOrder, hOrdered, hSharp, hSmall, hOut, hMatch, hIn⟩ :=
    hExtract u hBound hSourceNonstationary
  refine ⟨hSame, hSourceNonstationary, ?_⟩
  by_cases hZ : ∀ i, (p i).concentration = ∅
  · obtain ⟨P, _, _, _, hLength, hIso⟩ := hChain D hH hRound δ hδ hδC hSelected
      u σ c p hχ hBound hSourceNonstationary hSourceIndex hσ hCount hOrder hOrdered hSmall hZ
    obtain ⟨b, hLevels, hBreaking, _, hIso'⟩ := P.exists_brokenStrip
    have hEnergy : b.energy = (u 0).energy := by
      obtain ⟨_, _, _, hEnergyLimit, _⟩ := hBreaking
      apply tendsto_nhds_unique hEnergyLimit
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop (𝓝 (u 0).energy)) using 1
      funext n
      exact hSame (P.subsequence n)
    refine Or.inl ⟨P.subsequence, b, P.strictMono, hBreaking,
      (by omega), (by omega), hEnergy, ?_⟩
    intro hTwo
    exact hIso' (hIso (by omega))
  have hLevel (i : Fin (N + 1)) := hNative D hH hRound δ hδ hδF
    (p i).input (p i).output (p i).strip
  choose T hCert R index hIndex hPhase using hLevel
  have hPos (i : Fin (N + 1)) (hi : (p i).strip.Nonstationary) : 1 ≤ index i :=
    hPositive D hH hRound δ hδ hδP (p i).input (p i).output (p i).strip hi
      (Classical.choice (hSelected (p i).input (p i).output (p i).strip hi))
      (T i) (index i) (hIndex i)
  have hNonneg (i : Fin (N + 1)) : 0 ≤ index i := by
    by_cases hi : (p i).strip.Nonstationary
    · exact le_trans (by omega) (hPos i hi)
    have h := hZero D hH hRound δ hδ hδZ (p i).input (p i).output (p i).strip
      (T i) (hCert i) (index i) (hIndex i) hi
    omega
  have hDefect := hRelative D hH hRound δ hδ hδR input output (u 0) T₀ 2 hCert₀ hIndex₀
    N (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
    T index hCert hIndex hOut hMatch hIn
  have hAtomsNonneg (i) : 0 ≤ ∑ z ∈ (p i).concentration, trineConcentrationCost z :=
    Finset.sum_nonneg fun z _ ↦ (trineConcentrationCost_pos z).le
  have hAtomTotal : 2 * Real.pi ≤
      ∑ i, ∑ z ∈ (p i).concentration, trineConcentrationCost z := by
    obtain ⟨i, hi⟩ := not_forall.1 hZ
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hi
    exact (two_pi_le_trineConcentrationCost z).trans
      ((Finset.single_le_sum (fun w _ ↦ (trineConcentrationCost_pos w).le) hz).trans
        (Finset.single_le_sum (fun j _ ↦ hAtomsNonneg j) (Finset.mem_univ i)))
  have hDefectLower : 2 * Real.pi ≤ (u 0).energy - ∑ i, (p i).strip.energy := by
    have h := hSharp
    rw [Finset.sum_add_distrib] at h
    linarith
  have hSumNonneg : (0 : ℤ) ≤ ∑ i, index i := Finset.sum_nonneg fun i _ ↦ hNonneg i
  have hScaledNonpos : Real.pi * ((∑ i, index i : ℤ) : ℝ) ≤ 0 := by
    have h := hDefect
    rw [Int.cast_sub, Int.cast_ofNat] at h
    nlinarith only [h, hDefectLower]
  have hSumZero : (∑ i, index i : ℤ) = 0 := by
    have hScaledZero := le_antisymm hScaledNonpos
      (mul_nonneg Real.pi_pos.le (Int.cast_nonneg hSumNonneg))
    have hReal := (mul_eq_zero.mp hScaledZero).resolve_left Real.pi_ne_zero
    exact_mod_cast hReal
  have hEachZero (i) : index i = 0 := by
    apply le_antisymm _ (hNonneg i)
    exact (Finset.single_le_sum (fun j _ ↦ hNonneg j) (Finset.mem_univ i)).trans_eq hSumZero
  have hStationary (i) : ¬(p i).strip.Nonstationary := by
    intro hi
    have h := hPos i hi
    rw [hEachZero i] at h
    omega
  have hEnergyZero (i) : (p i).strip.energy = 0 :=
    trineStrip_energy_eq_zero_of_not_nonstationary (p i).strip (hStationary i)
  have hEnergySumZero : (∑ i, (p i).strip.energy) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hEnergyZero i
  have hCriticalEnergy : (u 0).energy = 2 * Real.pi := by
    simpa only [hEnergySumZero, sub_zero, hSumZero, Int.cast_ofNat, mul_comm] using hDefect
  have hCriticalBudget : (∑ i, ((p i).strip.energy +
      ∑ z ∈ (p i).concentration, trineConcentrationCost z)) ≤ 2 * Real.pi := by
    simpa only [hCriticalEnergy] using hSharp
  rcases trineSelectedStripProfiles_criticalEnergy_alternative p hCriticalBudget with hEmpty | hAtom
  · exact (hZ hEmpty).elim
  obtain ⟨hN, z, hBoundary, hConcentration, hEZero, hStat⟩ := hAtom
  subst N
  change (p 0).input = input at hIn
  have hEnds : input = output := by
    have h := stationaryStrip_endpoints D (p 0).strip hStat
    rw [hIn, ← hOut] at h
    exact h.symm
  have hSmall₀ : ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      radius ≤ |s - c 0 n| → (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨radius, hradius, hsmall⟩ := hSmall η hη
    refine ⟨radius, hradius, hsmall.mono fun n hn s hs ↦ hn s ?_⟩
    intro i
    have hi : i = 0 := Fin.ext (by omega)
    simpa only [hi] using hs
  exact Or.inr ⟨⟨χ, hχ, σ, hσ, c 0, p 0, z, hBoundary, hConcentration,
    hIn, hOut.symm, hEZero, hStat, hEnds,
    (fun n ↦ (hSame n).trans hCriticalEnergy), hSmall₀⟩⟩

end JainFirst.Pairwise.TrineAmbient
