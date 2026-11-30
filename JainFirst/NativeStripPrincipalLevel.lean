module

public import JainFirst.HamiltonianStripConcentration
public import JainFirst.NativeStripSliceWidth
public import JainFirst.HomogeneousStripFilledLimit
public import JainFirst.NativeStripLimitRealization
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.HomogeneousStripFilledLimit
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.StableExtraction3Source
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubbleAccounting

/-!
# An actual principal level of a bounded-energy native strip sequence

The same finite concentration subsequence determines one smooth filled
strip for the original Hamiltonian and structure. Its two end chords come
from its own finite-area limits. Values and compact-window energies off
the concentration set converge in the original geometric representation.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- Bounded-energy native strips have a smooth filled principal level for
the same pair, with actual recovered end chords and labelled edge traces.
Mass of each compact window off concentration tends to the native mass
of this very level; the original concentrations retain their budget. -/
theorem exists_hamiltonianStrip_principal_level
    (P : StripData form) (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hdisc : IsDiscrete (chordInitialPoints P L₀ L₁)) :
    ∃ δ > 0, ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (input' output' : HamiltonianChord P L₀ L₁)
        (v : Strip P input' output'),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v.complexMap atTop
          (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (chordFlowStraightenedStrip hω (u (σ n))).complexMap)
          (chordFlowStraightenedStrip hω v).complexMap atTop (complexStrip \ ↑Z) ∧
        (∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
          ‖fderivWithin ℝ (e ∘ (chordFlowStraightenedStrip hω (u (σ n))).complexMap)
            complexStrip z‖ ≤ C) ∧ v.energy ≤ A ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          Tendsto (fun n ↦ ∫ z in K, (u (σ n)).complexDensity z) atTop
            (𝓝 (∫ z in K, v.complexDensity z)) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_hamiltonianStrip_concentration_subseq P hω he he'
    hj₀ hj₁ hL₀ hL₁
  refine ⟨δ, hδ, ?_⟩
  intro input output u A hA
  obtain ⟨σ, Z, vPhys, v, hσ, hZS, hcard, hmass, _, hvalPhys, hside₀, hside₁,
    hv, hval, hTransport, hgrad⟩ := hsub u hA
  let D := chordFlowStraightenedData P hω
  let u' (n : ℕ) := chordFlowStraightenedStrip hω (u (σ n))
  have hH : ∀ t x, D.hamiltonian (t, x) = 0 := fun _ _ ↦ rfl
  let S := complexStrip \ (Z : Set ℂ)
  let Ω := U \ (Z : Set ℂ)
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  let L₁' := chordFlow P 0 1 ⁻¹' L₁
  let j₁' := chordFlow P 1 0 ∘ j₁
  have hL₁' : L₁' = range j₁' := by
    change chordFlow P 0 1 ⁻¹' L₁ = range (chordFlow P 1 0 ∘ j₁)
    rw [hL₁, chordFlowReverse_range P hω j₁]
  have hj₁' := chordFlowReverse_lagrangianEmbedding P hω hj₁ 1
  have hA' (n : ℕ) : (u' n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u (σ n))).trans_le (hA (σ n))
  obtain ⟨hsm, hCR, hjets⟩ := homogeneousStrip_limit_closed_smooth he he'
    hω.isNondegenerate hj₀ hj₁' hL₀ hL₁' u' hH Z hv hval hgrad
  have hsmΩ := hsm.mono hΩS
  have hvalΩ := hval.mono hΩS
  have hAΩ (n : ℕ) : (∫ z in Ω, (u' n).complexDensity z) ≤ A :=
    (setIntegral_le_integral (u' n).integrable_complexDensity
      (Eventually.of_forall (u' n).complexDensity_nonneg)).trans
        ((u' n).integral_complexDensity.trans_le (hA' n))
  obtain ⟨ha, hArea⟩ := (homogeneousStrip_limit_local_mass u' hH hΩ (fun _ hz ↦ hz.1)
    hsmΩ hvalΩ (fun p ↦ hjets p 1)).2 hΩ.measurableSet Subset.rfl (Eventually.of_forall hAΩ)
  have htrace₀ (z : ℂ) (hz : z ∈ S) (hz₀ : z.im = 0) : v z ∈ L₀ := by
    have h := hTransport z hz
    rw [hz₀, chordFlow_self] at h
    exact h ▸ hside₀ z hz hz₀
  have htrace₁ (z : ℂ) (hz : z ∈ S) (hz₁ : z.im = 1) : v z ∈ L₁' := by
    have h := hTransport z hz
    change chordFlow P 0 1 (v z) ∈ L₁
    rw [hz₁] at h
    exact h ▸ hside₁ z hz hz₁
  obtain ⟨w, hwv, hw, hwCR, hw₀, hw₁, hwa, hwas⟩ := exists_homogeneousStrip_filled_limit
    hω hj₀ hj₁' hL₀ hL₁' Z hZS hsm hCR htrace₀ htrace₁ ha
  have hwid := nativeStrip_limit_sliceWidth he he' hω hj₀ hj₁' hL₀ hL₁' u' hH
    hA' Z hval hgrad hsmΩ (fun p ↦ hjets p 1)
  obtain ⟨B, hB⟩ := Z.finite_toSet.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hWidth (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (w ((s : ℂ) + t • Complex.I)) (w (s : ℂ)) < ε := by
    obtain ⟨R, hR⟩ := hwid ε hε
    refine ⟨max R (B + 1), fun s hs t ht ↦ ?_⟩
    have hb : B < |s| := (lt_add_of_pos_right _ one_pos).trans_le
      ((le_max_right _ _).trans hs)
    have hne (t : ℝ) : (s : ℂ) + t • Complex.I ∉ Z := by
      intro hz
      have h := (abs_re_le_norm ((s : ℂ) + t • Complex.I)).trans (mem_closedBall_zero_iff.1 (hB hz))
      have hre : ((s : ℂ) + t • Complex.I).re = s := by simp
      rw [hre] at h
      exact (not_lt_of_ge h) hb
    have hne' : (s : ℂ) ∉ Z := by simpa using hne 0
    rw [hwv (hne t), hwv hne']
    exact hR s ((le_max_left _ _).trans hs) t ht
  have hCompact₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hClosed₁ : IsClosed L₁ := hL₁ ▸ (isCompact_range hj₁.isEmbedding.continuous).isClosed
  obtain ⟨p, q, Wv, hWv, hDensity, hEnergy⟩ := exists_hamiltonianStrip_of_straightened_limit P
    hω hCompact₀ hClosed₁ hdisc hw hwCR hw₀ hw₁ hwa hWidth
  have hClose : complexStrip =ᵐ[(volume : Measure ℂ)] U := by
    simpa using nativeStrip_closed_ae_open_offFinset (∅ : Finset ℂ)
  have hE : Wv.energy ≤ A := by
    rw [hEnergy, ← setIntegral_congr_set hClose, hwas]
    exact hArea
  have hlim : TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap)
      Wv.complexMap atTop S := by
    apply hvalPhys.congr_right
    intro z hz
    rw [hWv z hz.1, hwv hz.2]
    exact hTransport z hz
  have hlimStraight : TendstoLocallyUniformlyOn (fun n ↦ (u' n).complexMap)
      (chordFlowStraightenedStrip hω Wv).complexMap atTop S := by
    apply hval.congr_right
    intro z hz
    have h := chordFlowStraightenedStrip_complexMap_recover hω Wv hz.1
    rw [hWv z hz.1, hwv hz.2] at h
    have hh := congrArg (chordFlow P z.im 0) h
    simpa only [chordFlow_trans P hω.isNondegenerate, chordFlow_self] using hh.symm
  refine ⟨σ, Z, p, q, Wv, hσ, hZS, hcard, hmass, hlim, hlimStraight, hgrad, hE, ?_⟩
  intro K hK hKS
  have hloc := tendsto_nativeCompactMass_of_homogeneous_jets he.isEmbedding he' u' hH Z
    hsmΩ hvalΩ (fun p ↦ hjets p 1) hK hKS (hgrad K hK hKS)
  have hEq (z : ℂ) (hz : z ∈ K) : Wv.complexDensity z =
      Ω.indicator (boundaryAreaDensity form v univ) z := by
    by_cases hzU : z ∈ U
    · have hzΩ : z ∈ Ω := ⟨hzU, (hKS hz).2⟩
      have hd : mfderiv Iℂ I w z = mfderiv Iℂ I v z :=
        (eventuallyEq_of_mem (hΩ.mem_nhds hzΩ) (fun _ h ↦ hwv h.2)).mfderiv_eq
      rw [hDensity z hzU, indicator_of_mem hzΩ, boundaryAreaDensity, boundaryAreaDensity,
        mfderivWithin_of_mem_nhds (mem_of_superset ((isOpen_Ioo.preimage
          continuous_im).mem_nhds hzU) hUS), mfderivWithin_univ, hd, hwv hzΩ.2]
    · have hn : z ∉ Ω := fun hz ↦ hzU hz.1
      rw [Strip.complexDensity, indicator_of_notMem (show
        z ∉ Complex.equivRealProdCLM ⁻¹' openStrip from hzU), indicator_of_notMem hn]
  have hEqArea : (∫ z in K, Wv.complexDensity z) =
      ∫ z in K ∩ Ω, boundaryAreaDensity form v univ z := by
    rw [← setIntegral_indicator hΩ.measurableSet]
    exact setIntegral_congr_fun hK.measurableSet hEq
  rw [hEqArea]
  simpa only [u', Ω, Set.preimage, chordFlowStraightenedStrip_complexDensity] using hloc

end JainFirst.Floer.V4
