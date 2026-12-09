module

public import JainFirst.NativeStripShiftMass
public import JainFirst.StripCompactnessHamiltonianArea
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubbleAccounting
import all JainFirst.Floer.Strip
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Original strip mass at retained centres

This module keeps the original Hamiltonian density and the literal longitudinal
translation. The compact-mass readback interface is discharged for both paper
geometries in `Reading`; it is not an extra compactification hypothesis.
A nonstationary strip captures positive mass in a compact interior slab, so
this mass is separated from every shrinking disc core at either original edge.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

/-- The actual compact physical mass is read from convergence of actual strips.
Both concrete paper geometries satisfy this by their published body-mass theorem. -/
def CompactMassReadback (A : StripData form) (L₀ L₁ : Set M) : Prop :=
  ∀ {i o i' o' : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A i o) (v : Strip A i' o'),
    TendstoLocallyUniformlyOn (fun n ↦ (w n).complexMap) v.complexMap atTop complexStrip →
    ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
      Tendsto (fun n ↦ ∫ z in K, (w n).complexDensity z) atTop
        (𝓝 (∫ z in K, v.complexDensity z))

/-- Compact convergence on the closed strip is locally uniform there, including its edges. -/
theorem locallyUniformOn_of_compact_strip
    {f : ℕ → ℂ → M} {g : ℂ → M}
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip → TendstoUniformlyOn f g atTop K) :
    TendstoLocallyUniformlyOn f g atTop complexStrip := by
  intro U hU z hz
  let K := complexStrip ∩ closedBall z 1
  have hK : IsCompact K := (isCompact_closedBall z 1).inter_left isClosed_complexStrip
  refine ⟨K, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z zero_lt_one)), ?_⟩
  exact h K hK inter_subset_left U hU

/-- Real-source compact-window convergence is the same literal complex reading
of the translated strips. No centre or subsequence is changed. -/
theorem translated_values_locallyUniform
    {i o i' o' : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A i o) (v : Strip A i' o') (c : ℕ → ℝ)
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n,0)))
        (stripMap v.map) atTop K) :
    TendstoLocallyUniformlyOn (fun n ↦ ((w n).longitudinalShift (c n)).complexMap)
      v.complexMap atTop complexStrip := by
  apply locallyUniformOn_of_compact_strip
  intro K hK hKS
  have hImage : Complex.equivRealProdCLM '' K ⊆ closedStrip := by
    rintro q ⟨z,hz,rfl⟩
    exact hKS hz
  have hc := ((h _ (hK.image Complex.equivRealProdCLM.continuous) hImage).comp
    Complex.equivRealProdCLM).mono (subset_preimage_image _ K)
  refine hc.congr (Eventually.of_forall fun n z _ ↦ ?_)
  rw [Strip.longitudinalShift_complexMap]
  change stripMap (w n).map (Complex.equivRealProdCLM z + (c n,0)) =
    stripMap (w n).map (Complex.equivRealProdCLM (z + (c n : ℂ)))
  rw [map_add]
  rfl

/-- Compact-window mass convergence uses the original source density on the
literal translated footprint at the same retained centre. -/
theorem translated_compactMass_tendsto
    (hMass : CompactMassReadback A L₀ L₁)
    {i o i' o' : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A i o) (v : Strip A i' o') (c : ℕ → ℝ)
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n,0)))
        (stripMap v.map) atTop K)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ complexStrip) :
    Tendsto (fun n ↦ ∫ z in affineFootprint (c n : ℂ) 1 K, (w n).complexDensity z)
      atTop (𝓝 (∫ z in K, v.complexDensity z)) := by
  have H := hMass (fun n ↦ (w n).longitudinalShift (c n)) v
    (translated_values_locallyUniform w v c h) K hK hKS
  exact H.congr fun n ↦ (w n).longitudinalShift_mass (c n) hK.measurableSet

/-- The fixed interior exhaustion stays a positive distance from both original
strip edges at every stage. -/
def interiorMassWindow (k : ℕ) : Set ℂ :=
  Complex.equivRealProdCLM ⁻¹' Icc
    (-((k : ℝ) + 1), 1 / ((k : ℝ) + 2))
    ((k : ℝ) + 1, 1 - 1 / ((k : ℝ) + 2))

theorem interiorMassWindow_compact (k : ℕ) : IsCompact (interiorMassWindow k) :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.2 isCompact_Icc

theorem interiorMassWindow_slab (k : ℕ) {z : ℂ} (hz : z ∈ interiorMassWindow k) :
    1 / ((k : ℝ) + 2) ≤ z.im ∧ z.im ≤ 1 - 1 / ((k : ℝ) + 2) :=
  ⟨hz.1.2,hz.2.2⟩

theorem interiorMassWindow_subset (k : ℕ) :
    interiorMassWindow k ⊆ Complex.equivRealProdCLM ⁻¹' openStrip := by
  intro z hz
  obtain ⟨hl,hr⟩ := interiorMassWindow_slab k hz
  have hpos : 0 < 1 / ((k : ℝ) + 2) := by positivity
  change 0 < z.im ∧ z.im < 1
  exact ⟨hpos.trans_le hl,by linarith⟩

/-- The interior compact windows exhaust the actual full geometric strip energy. -/
theorem tendsto_interiorMassWindow
    {i o : HamiltonianChord A L₀ L₁} (v : Strip A i o) :
    Tendsto (fun k ↦ ∫ z in interiorMassWindow k, v.complexDensity z) atTop (𝓝 v.energy) := by
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hleft : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hright : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim := v.tendsto_integral_density_rectangles hleft hright hδ
    (show Tendsto (fun k ↦ 1 - δ k) atTop (𝓝 1) by
      simpa only [sub_zero] using tendsto_const_nhds.sub hδ)
    (fun k ↦ by dsimp [δ]; positivity)
    (fun k ↦ by
      have hp : 0 < δ k := by dsimp [δ]; positivity
      linarith)
  refine hlim.congr fun k ↦ ?_
  have hmp : MeasurePreserving Complex.equivRealProdCLM :=
    Complex.volume_preserving_equiv_real_prod
  calc
    (∫ q in Icc (-((k : ℝ) + 1), δ k) ((k : ℝ) + 1, 1 - δ k), stripDensity A v.map q) =
        ∫ z in interiorMassWindow k, stripDensity A v.map (Complex.equivRealProdCLM z) :=
      (hmp.setIntegral_preimage_emb Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding _ _).symm
    _ = ∫ z in interiorMassWindow k, v.complexDensity z := by
      apply setIntegral_congr_fun (interiorMassWindow_compact k).measurableSet
      intro z hz
      rw [Strip.complexDensity, indicator_of_mem (interiorMassWindow_subset k hz)]

/-- A nonstationary strip has positive mass on one compact slab strictly
between the original boundary lines. -/
theorem exists_positive_interior_mass
    {i o : HamiltonianChord A L₀ L₁} (v : Strip A i o) (hv : v.Nonstationary) :
    ∃ (K : Set ℂ) (δ : ℝ), IsCompact K ∧ 0 < δ ∧
      (∀ z ∈ K, δ ≤ z.im ∧ z.im ≤ 1 - δ) ∧
      0 < ∫ z in K, v.complexDensity z := by
  obtain ⟨k,hk⟩ := ((tendsto_interiorMassWindow v).eventually
    (lt_mem_nhds (v.energy_pos_of_nonstationary_hamiltonian hv))).exists
  exact ⟨interiorMassWindow k,1 / ((k : ℝ) + 2),interiorMassWindow_compact k,
    by positivity,fun z hz ↦ interiorMassWindow_slab k hz,hk⟩

/-- Positive interior mass is captured on the original sequence at the same
longitudinal centre used by its compact-window reading. -/
theorem exists_positive_translated_mass
    (hMass : CompactMassReadback A L₀ L₁)
    {i o i' o' : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A i o) (v : Strip A i' o') (c : ℕ → ℝ)
    (hv : v.Nonstationary)
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n,0)))
        (stripMap v.map) atTop K) :
    ∃ (K : Set ℂ) (δ mass : ℝ), IsCompact K ∧ 0 < δ ∧
      (∀ z ∈ K, δ ≤ z.im ∧ z.im ≤ 1 - δ) ∧ 0 < mass ∧
      Tendsto (fun n ↦ ∫ z in affineFootprint (c n : ℂ) 1 K, (w n).complexDensity z)
        atTop (𝓝 mass) := by
  obtain ⟨K,δ,hK,hδ,hslab,hpos⟩ := exists_positive_interior_mass v hv
  have hKS : K ⊆ complexStrip := fun z hz ↦
    ⟨hδ.le.trans (hslab z hz).1,by linarith [(hslab z hz).2]⟩
  exact ⟨K,δ,∫ z in K, v.complexDensity z,hK,hδ,hslab,hpos,
    translated_compactMass_tendsto hMass w v c h hK hKS⟩

end JainFirst.Unconditional.NativeLimitUniqueness
