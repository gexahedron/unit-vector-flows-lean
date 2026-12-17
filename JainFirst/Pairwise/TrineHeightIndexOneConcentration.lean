module

public import JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain
public import JainFirst.Pairwise.TrineHeightSelectedIndexPhase
public import JainFirst.Pairwise.TrineHeightRegularIndexPositive
public import JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy
public import JainFirst.Pairwise.TrineHeightRelativeChainIndex

/-!
# Concentration and breaking exclusion for actual index-one strips

The sharp original-density budget and the source-minus-chain energy-index
identity exclude every concentration point at full index one. The actual
indices of stationary profiles are zero, while regular nonstationary
profiles have positive index. The resulting selected family has one member.
No bound on the energies is supplied: the original index comparison first
proves that every strip in the fixed-ended source sequence has one energy.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private theorem indexOne_concentration_budget
    {N : ℕ} (E : Fin (N + 1) → ℝ) (Z : Fin (N + 1) → Finset ℂ)
    (index : Fin (N + 1) → ℤ) {A : ℝ}
    (hNonneg : ∀ i, 0 ≤ index i)
    (hPositive : ∀ i, Z i = ∅ → 1 ≤ index i)
    (hBudget : (∑ i, (E i + ∑ z ∈ Z i, trineConcentrationCost z)) ≤ A)
    (hRelative : A - ∑ i, E i = Real.pi * ((1 - ∑ i, index i : ℤ) : ℝ)) :
    (∀ i, Z i = ∅) ∧ N = 0 ∧ (∑ i, index i) = 1 ∧ (∑ i, E i) = A := by
  classical
  have hCost (i : Fin (N + 1)) : 0 ≤ ∑ z ∈ Z i, trineConcentrationCost z :=
    Finset.sum_nonneg fun z _ ↦ (trineConcentrationCost_pos z).le
  have hIndex : 0 ≤ ∑ i, index i := Finset.sum_nonneg fun i _ ↦ hNonneg i
  have hIndexR : 0 ≤ ((∑ i, index i : ℤ) : ℝ) := by exact_mod_cast hIndex
  have hRel : A - ∑ i, E i = Real.pi * (1 - ((∑ i, index i : ℤ) : ℝ)) := by
    simpa only [Int.cast_sub, Int.cast_one] using hRelative
  rw [Finset.sum_add_distrib] at hBudget
  have hAtomBound : (∑ i, ∑ z ∈ Z i, trineConcentrationCost z) ≤ Real.pi := by
    nlinarith [mul_nonneg Real.pi_pos.le hIndexR]
  have hZ (i : Fin (N + 1)) : Z i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro z hz
    have hzCost : 2 * Real.pi ≤ ∑ z ∈ Z i, trineConcentrationCost z :=
      (two_pi_le_trineConcentrationCost z).trans
        (Finset.single_le_sum (fun w _ ↦ (trineConcentrationCost_pos w).le) hz)
    have hiCost : (∑ z ∈ Z i, trineConcentrationCost z) ≤
        ∑ j, ∑ z ∈ Z j, trineConcentrationCost z :=
      Finset.single_le_sum (fun j _ ↦ hCost j) (Finset.mem_univ i)
    linarith [Real.pi_pos]
  have hCount : ((N + 1 : ℕ) : ℤ) ≤ ∑ i, index i := by
    calc
      ((N + 1 : ℕ) : ℤ) = ∑ _i : Fin (N + 1), (1 : ℤ) := by simp
      _ ≤ ∑ i, index i := Finset.sum_le_sum fun i _ ↦ hPositive i (hZ i)
  have hEnergy : (∑ i, E i) ≤ A := by
    simpa only [hZ, Finset.sum_empty, Finset.sum_const_zero, add_zero] using hBudget
  have hOneLe : (∑ i, index i) ≤ 1 := by
    have hm : 0 ≤ Real.pi * (1 - ((∑ i, index i : ℤ) : ℝ)) := by
      rw [← hRel]
      exact sub_nonneg.2 hEnergy
    have hs : ((∑ i, index i : ℤ) : ℝ) ≤ 1 :=
      sub_nonneg.1 (nonneg_of_mul_nonneg_right hm Real.pi_pos)
    exact_mod_cast hs
  have hN : N = 0 := by omega
  have hSum : (∑ i, index i) = 1 := by omega
  refine ⟨hZ, hN, hSum, ?_⟩
  rw [hSum, sub_self, Int.cast_zero, mul_zero] at hRelative
  exact (sub_eq_zero.mp hRelative).symm

/-- At one weight interval before the datum, every fixed-ended sequence
of actual regular index-one nonstationary strips has a single selected
profile, no concentration, matching exterior chords and exactly its source
energy. An energy bound and a concentration-exclusion premise are absent. -/
theorem exists_trineHeight_family_uniform_indexOne_single_selected
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output),
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 1) →
        (∀ n, (u n).Nonstationary) →
        ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (p : TrineSelectedStripProfile (u ∘ σ) c χ),
          StrictMono σ ∧ (∀ n, (u n).energy = (u 0).energy) ∧
          p.concentration = ∅ ∧ output = p.output ∧ p.input = input ∧
          p.strip.energy = (u 0).energy ∧
          (∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
            R ≤ |s - c n| → (u (σ n)).longitudinalWindowMass s 2 < η) := by
  classical
  obtain ⟨κP, hκP, hPhase⟩ := exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  obtain ⟨κPos, hκPos, hPositive⟩ :=
    exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter ε hε hπ
  obtain ⟨κZ, hκZ, hZero⟩ := exists_trineHeight_family_uniform_stationary_index_zero ε hε hπ
  obtain ⟨κR, hκR, hRelative⟩ := exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ
  refine ⟨min κP (min κPos (min κZ κR)),
    lt_min hκP (lt_min hκPos (lt_min hκZ hκR)),
    fun D hH hRound δ hδ hδκ hSelected ↦ ?_⟩
  have hδP := hδκ.trans_le (min_le_left _ _)
  have hRest := hδκ.trans_le (min_le_right _ _)
  have hδPos := hRest.trans_le (min_le_left _ _)
  have hRest' := hRest.trans_le (min_le_right _ _)
  have hδZ := hRest'.trans_le (min_le_left _ _)
  have hδR := hRest'.trans_le (min_le_right _ _)
  obtain ⟨χ, hχ, hExtract⟩ := exists_prescribedHeight_profile_chain_with_concentration ε D hH hε hπ
  refine ⟨χ, hχ, ?_⟩
  intro input output u hOne hu
  obtain ⟨T₀, hCert₀, hIndex₀⟩ := hOne 0
  have hConstant (n : ℕ) : (u n).energy = (u 0).energy := by
    obtain ⟨Tn, hCertn, hIndexn⟩ := hOne n
    have h := hRelative D hH hRound δ hδ hδR input output (u n) Tn 1 hCertn hIndexn
      0 (fun _ ↦ input) (fun _ ↦ output) (fun _ ↦ u 0) (fun _ ↦ T₀) (fun _ ↦ (1 : ℤ))
      (fun _ ↦ hCert₀) (fun _ ↦ hIndex₀) rfl (fun i ↦ i.elim0) rfl
    apply sub_eq_zero.mp
    simpa using h
  obtain ⟨N, σ, c, p, hσ, _, hOrder, _, hBudget, hSmall, hOut, hMatch, hIn⟩ :=
    hExtract u (fun n ↦ (hConstant n).le) hu
  have hProfileIndex (i : Fin (N + 1)) :=
    hPhase D hH hRound δ hδ hδP (p i).input (p i).output (p i).strip
  choose T hCert R index hIndex hCapped using hProfileIndex
  have hPos (i : Fin (N + 1)) (hi : (p i).strip.Nonstationary) : 1 ≤ index i :=
    hPositive D hH hRound δ hδ hδPos (p i).input (p i).output (p i).strip hi
      (Classical.choice (hSelected (p i).input (p i).output (p i).strip hi))
      (T i) (index i) (hIndex i)
  have hNonneg (i : Fin (N + 1)) : 0 ≤ index i := by
    by_cases hi : (p i).strip.Nonstationary
    · exact (by norm_num : (0 : ℤ) ≤ 1).trans (hPos i hi)
    have hz := hZero D hH hRound δ hδ hδZ (p i).input (p i).output (p i).strip
      (T i) (hCert i) (index i) (hIndex i) hi
    omega
  have hRel := hRelative D hH hRound δ hδ hδR input output (u 0) T₀ 1 hCert₀ hIndex₀
    N (fun i ↦ (p i).input) (fun i ↦ (p i).output) (fun i ↦ (p i).strip)
    T index hCert hIndex hOut hMatch hIn
  obtain ⟨hZ, hN, _, hEnergy⟩ := indexOne_concentration_budget
    (fun i ↦ (p i).strip.energy) (fun i ↦ (p i).concentration) index hNonneg
    (fun i hi ↦ hPos i (trineSelectedStripProfile_nonstationary_of_concentration_empty (p i) hi))
    hBudget hRel
  subst N
  refine ⟨σ, c 0, p 0, hσ, hConstant, hZ 0, hOut, ?_, ?_, ?_⟩
  · simpa using hIn
  · simpa using hEnergy
  intro η hη
  obtain ⟨R, hR, hTail⟩ := hSmall η hη
  refine ⟨R, hR, ?_⟩
  filter_upwards [hTail] with n hn s hs
  apply hn s
  intro i
  have hi : i = 0 := Fin.ext (by have hi := i.isLt; omega)
  simpa only [hi] using hs

end JainFirst.Pairwise.TrineAmbient
