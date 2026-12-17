module

public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CrossBlock.Compactness.Concentration
public import JainFirst.Unconditional.CrossBlock.Compactness.CompactMass
public import JainFirst.Unconditional.CrossBlock.Compactness.EdgeJets
public import JainFirst.Unconditional.CrossBlock.Compactness.StripFillings
public import JainFirst.Unconditional.CrossBlock.Compactness.SliceWidth
public import JainFirst.Unconditional.CrossBlock.Compactness.LimitRealization
public import JainFirst.HomogeneousStripLimitMass
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubbleAccounting

/-!
# An actual principal level of a bounded-energy strip sequence confined to a compact region

Package P6 of `research/agents/cross_block_bubbles/compactness/PLAN.md`: zero-Hamiltonian confined version of
`exists_hamiltonianStrip_principal_level` (NativeStripPrincipalLevel:55), the waist of the extraction.

The base theorem straightens the Hamiltonian by the chord flow (which needs `CompactSpace M`) and works with the
homogeneous straightened sequence. For zero Hamiltonian the sequence is already homogeneous, so the confined proof is
the base proof with the straightening removed (the identity in place of the flow):

* the concentration subsequence is P5b's `exists_homogeneousStrip_concentration_subseq_confined`;
* closed-edge smoothness and the jets are P5a's `homogeneousStrip_limit_closed_smooth_closedLabels`;
* the filling is P5a's `exists_homogeneousStrip_filled_limit_confined` (values in `K`);
* the slice width is `nativeStrip_limit_sliceWidth_confined`;
* the realization as an actual strip is the zero-Hamiltonian lemma `exists_homogeneousStrip_of_filled_limit`
  (compactification with the compact lower label `L₀ ∩ K`, in place of the base use of `IsCompact L₀` from the
  compact carrier, NativeStripPrincipalLevel:141);
* compact-window masses converge by P5b's `tendsto_nativeCompactMass_of_homogeneous_jets_confined`.

The straightened conjuncts of the base conclusion disappear; the embedded gradient bound is stated on the actual
maps, and the level takes values in `K`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

/-- Copy of the private `nativeStrip_closed_ae_open_offFinset` of HomogeneousStripFilledLimit: the closed strip and
the open strip minus a finite set agree almost everywhere. -/
private theorem nativeStrip_closed_ae_open_offFinset_confined (Z : Finset ℂ) :
    complexStrip =ᵐ[(volume : Measure ℂ)] U \ (Z : Set ℂ) := by
  have h₀ : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (Complex.volume_setOf_im_eq 0)
  have h₁ : ∀ᵐ z : ℂ ∂volume, z.im ≠ 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Complex.volume_setOf_im_eq 1)
  have hZ : ∀ᵐ z : ℂ ∂volume, z ∉ (Z : Set ℂ) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.measure_zero volume)
  filter_upwards [h₀, h₁, hZ] with z hz₀ hz₁ hz
  change z.im ∈ Icc (0 : ℝ) 1 ↔ z.im ∈ Ioo (0 : ℝ) 1 ∧ z ∉ Z
  exact ⟨fun h ↦ ⟨⟨lt_of_le_of_ne h.1 (Ne.symm hz₀), lt_of_le_of_ne h.2 hz₁⟩, hz⟩,
    fun h ↦ Ioo_subset_Icc_self h.1⟩

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **Confined principal level.** Bounded-energy zero-Hamiltonian strips with values in a compact set `K` (of a
target which need not be compact, with closed labels) have, along one subsequence, a smooth filled principal level
for the same pair: an actual strip with constant end chords, with values in `K`. Values converge off a finite
concentration set, each point of which retains a common positive cost of the original density; embedded gradients
are bounded on compact sets off it, and compact-window masses off it converge to the mass of the level. -/
theorem exists_homogeneousStrip_principal_level_confined
    (P : StripData form) (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁} (u : ℕ → Strip P input output)
      {A : ℝ}, (∀ n, (u n).energy ≤ A) → (∀ n, range (u n).map ⊆ K) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (input' output' : HamiltonianChord P L₀ L₁)
        (v : Strip P input' output'),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v.complexMap atTop
          (complexStrip \ ↑Z) ∧
        (∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K',
          ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C) ∧
        v.energy ≤ A ∧ range v.map ⊆ K ∧
        ∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z →
          Tendsto (fun n ↦ ∫ z in K', (u (σ n)).complexDensity z) atTop
            (𝓝 (∫ z in K', v.complexDensity z)) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_homogeneousStrip_concentration_subseq_confined hω he he'
    hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hK
  refine ⟨δ, hδ, ?_⟩
  intro input output u A hA huK
  obtain ⟨σ, Z, v, hσ, hZS, hcard, hmass, hvc, hval, hside₀, hside₁, hgrad, hvK⟩ :=
    hsub u hA huK
  let u' (n : ℕ) := u (σ n)
  have hA' (n : ℕ) : (u' n).energy ≤ A := hA (σ n)
  have huK' (n : ℕ) : range (u' n).map ⊆ K := huK (σ n)
  let S := complexStrip \ (Z : Set ℂ)
  let Ω := U \ (Z : Set ℂ)
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  obtain ⟨hsm, hCR, hjets⟩ := homogeneousStrip_limit_closed_smooth_closedLabels he he'
    hω.isNondegenerate hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ u' hH Z hvc hval hgrad
  have hsmΩ := hsm.mono hΩS
  have hvalΩ := hval.mono hΩS
  have hAΩ (n : ℕ) : (∫ z in Ω, (u' n).complexDensity z) ≤ A :=
    (setIntegral_le_integral (u' n).integrable_complexDensity
      (Eventually.of_forall (u' n).complexDensity_nonneg)).trans
        ((u' n).integral_complexDensity.trans_le (hA' n))
  obtain ⟨ha, hArea⟩ := (homogeneousStrip_limit_local_mass u' hH hΩ (fun _ hz ↦ hz.1)
    hsmΩ hvalΩ (fun p ↦ hjets p 1)).2 hΩ.measurableSet Subset.rfl (Eventually.of_forall hAΩ)
  obtain ⟨w, hwv, hw, hwCR, hw₀, hw₁, hwa, hwas, hwK⟩ :=
    exists_homogeneousStrip_filled_limit_confined ⟨he', he.isEmbedding⟩ hω hj₀ hj₁ hL₀ hL₁
      hC₀ hC₁ hK Z hZS hsm hCR hside₀ hside₁ ha hvK
  have hwid := nativeStrip_limit_sliceWidth_confined he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hK u' hH
    huK' hA' Z hval hgrad hsmΩ (fun p ↦ hjets p 1)
  obtain ⟨B, hB⟩ := Z.finite_toSet.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hWidth (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (w ((s : ℂ) + t • Complex.I)) (w (s : ℂ)) < ε := by
    obtain ⟨R, hR⟩ := hwid ε hε
    refine ⟨max R (B + 1), fun s hs t ht ↦ ?_⟩
    have hb : B < |s| := (lt_add_of_pos_right _ one_pos).trans_le
      ((le_max_right _ _).trans hs)
    have hne (t : ℝ) : (s : ℂ) + t • Complex.I ∉ Z := by
      intro hz
      have h := (abs_re_le_norm ((s : ℂ) + t • Complex.I)).trans
        (mem_closedBall_zero_iff.1 (hB hz))
      have hre : ((s : ℂ) + t • Complex.I).re = s := by simp
      rw [hre] at h
      exact (not_lt_of_ge h) hb
    have hne' : (s : ℂ) ∉ Z := by simpa using hne 0
    rw [hwv (hne t), hwv hne']
    exact hR s ((le_max_left _ _).trans hs) t ht
  obtain ⟨p, q, Wv, hWv, hDensity, hEnergy, hWvK⟩ := exists_homogeneousStrip_of_filled_limit P
    hω hH hK hC₀ hC₁ hDisc hw hwCR hw₀ hw₁ hwa hWidth hwK
  have hClose : complexStrip =ᵐ[(volume : Measure ℂ)] U := by
    simpa using nativeStrip_closed_ae_open_offFinset_confined (∅ : Finset ℂ)
  have hE : Wv.energy ≤ A := by
    rw [hEnergy, ← setIntegral_congr_set hClose, hwas]
    exact hArea
  have hlim : TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap)
      Wv.complexMap atTop S := by
    apply hval.congr_right
    intro z hz
    rw [hWv z hz.1, hwv hz.2]
  refine ⟨σ, Z, p, q, Wv, hσ, hZS, hcard, hmass, hlim, hgrad, hE, hWvK, ?_⟩
  intro K' hK' hKS
  have hloc := tendsto_nativeCompactMass_of_homogeneous_jets_confined he.isEmbedding he' hK u'
    hH huK' Z hsmΩ hvalΩ (fun p ↦ hjets p 1) hK' hKS (hgrad K' hK' hKS)
  have hEq (z : ℂ) (hz : z ∈ K') : Wv.complexDensity z =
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
  have hEqArea : (∫ z in K', Wv.complexDensity z) =
      ∫ z in K' ∩ Ω, boundaryAreaDensity form v univ z := by
    rw [← setIntegral_indicator hΩ.measurableSet]
    exact setIntegral_congr_fun hK'.measurableSet hEq
  rw [hEqArea]
  exact hloc

end JainFirst.Unconditional.CrossBlock.Confined
