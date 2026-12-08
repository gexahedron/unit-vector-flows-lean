module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalGraphEnergy
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AmbientGraphReadback
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphEnergyMeasurable

/-! Transfer a uniform confined graph derivative estimate back to the
literal original embedded continuation strip. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy Floer Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

theorem transfer_fixed_physical_graph_gradient {form : SmoothTwoForm I M}
    {D : ContinuationData form} {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ,Y) ∞ ι) (Ω : SmoothTwoForm Ig (R2 × M))
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hf : form.IsNondegenerate)
    {lower upper : ChordInterval → Set M}
    {δg Cg : ℝ} (hδg : 0 < δg) (hCg : 0 ≤ Cg)
    (hg : ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D lower upper input output), MapsTo (stripMap u.map) closedStrip K →
      ∀ ⦃z : R2⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      ball z r ∩ closedStrip ⊆ A → |z.1| ≤ 5 / 4 →
      r ^ 2 + ∫ p in ball z r ∩ closedStrip, Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fixedPhysicalGraph (stripMap u.map)) p < δg →
      r ^ 2 * ‖fderivWithin ℝ ((Prod.map (id : R2 → R2) ι) ∘ fixedPhysicalGraph (stripMap u.map)) closedStrip z‖ ^ 2 ≤ Cg *
        (r ^ 2 + ∫ p in ball z r ∩ closedStrip, Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fixedPhysicalGraph (stripMap u.map)) p))
    (hpos : ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D lower upper input output), MapsTo (stripMap u.map) closedStrip K →
      ∀ p ∈ A ∩ openStrip, 0 ≤ Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fixedPhysicalGraph (stripMap u.map)) p) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D lower upper input output), MapsTo (stripMap u.map) closedStrip K →
      ∀ ⦃z : R2⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      ball z r ∩ closedStrip ⊆ A → |z.1| ≤ 5 / 4 →
      r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤ C *
        (r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p) := by
  let G := A ×ˢ K
  have hGC : IsCompact G := hA.prod hK
  have hig : ContMDiff Ig 𝓘(ℝ, R2 × Y) ∞ (Prod.map (id : R2 → R2) ι) := by
    exact (contMDiff_fst : ContMDiff Ig Ib ∞ (Prod.fst : R2 × M → R2)).prodMk_space
      (hι.comp contMDiff_snd)
  let GY := (Prod.map (id : R2 → R2) ι) '' G
  have hGYC : IsCompact GY := hGC.image hig.continuous
  have hπ : ContDiff ℝ 1 (Prod.snd : R2 × Y → Y) := contDiff_snd
  obtain ⟨B,hB,hread⟩ := exists_uniform_embedding_readback_derivative (V := R2) hπ hGYC
  obtain ⟨CE,hCE,henergy⟩ := exists_fixed_physical_graph_density_le hf D Ω hA hK
  let L := 1 + 4 * CE
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨δg / L,div_pos hδg hL,B^2 * Cg * L,by positivity,?_⟩
  intro input output u hConf z r hz hr hr4 hball hsz hsmall
  let S := ball z r ∩ closedStrip
  let w := fixedPhysicalGraph (stripMap u.map)
  let g := Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w
  let e := continuationDensity D u.map
  have hzA : z ∈ A := hball ⟨mem_ball_self hr,hz⟩
  have hS : MeasurableSet S := isOpen_ball.measurableSet.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hE : IntegrableOn e S := u.finiteEnergy.mono_set_ae (closedStrip_ae_le_openStrip inter_subset_right)
  have hw : ContMDiffOn Ib Ig ∞ w closedStrip := contMDiff_id.contMDiffOn.prodMk u.smooth
  have hcont : ContinuousOn g (ball z r ∩ openStrip) := by
    have hO : IsOpen (ball z r ∩ openStrip) := isOpen_ball.inter (isOpen_Ioo.preimage continuous_snd)
    have hp : ContMDiffOn Ib Ig 1 w (ball z r ∩ openStrip) :=
      (hw.of_le (by simp)).mono (fun _ h ↦ ⟨h.2.1.le,h.2.2.le⟩)
    let K0 : R2 → (R2 × M) → ℝ := fun _ _ ↦ 0
    have h0 : ∀ p : R2 × (R2 × M), Ω.hamiltonianVectorField (K0 p.1) p.2 = 0 :=
      fun p ↦ congrFun (Ω.hamiltonianVectorField_const 0) p.2
    have hZ : ContinuousOn (fun p : R2 × (R2 × M) ↦
        (⟨p.2, Ω.hamiltonianVectorField (K0 p.1) p.2⟩ : TangentBundle Ig (R2 × M)))
        ((ball z r ∩ openStrip) ×ˢ univ) := by
      simp_rw [h0]
      exact ((contMDiff_zeroSection (IB := Ig) (n := ∞) ℝ (TangentSpace Ig)).continuous.comp continuous_snd).continuousOn
    exact Ω.continuousOn_floerEnergyDensity hO hp hZ hZ
  have hb : ∀ p ∈ ball z r ∩ openStrip, 0 ≤ g p ∧ g p ≤ CE * (1 + e p) := by
    intro p hp
    have hps : p ∈ closedStrip := ⟨hp.2.1.le,hp.2.2.le⟩
    have hpA := hball ⟨hp.1,hps⟩
    exact ⟨hpos u hConf p ⟨hpA,hp.2⟩, henergy u hp.2 hpA (hConf hps)⟩
  have hG := graph_relative_energy_integrable hr hE hcont hb
  have hAE : ∀ᵐ p ∂volume.restrict S, p ∈ ball z r ∩ openStrip := by
    filter_upwards [ae_restrict_mem hS,
      ae_restrict_of_ae (closedStrip_ae_le_openStrip (S := S) inter_subset_right)] with q hq hh
    exact ⟨hq.1,hh hq⟩
  have hEn : 0 ≤ᵐ[volume.restrict S] e := by
    filter_upwards [hAE] with p hp
    exact u.density_nonneg hp.2
  have hGE : g ≤ᵐ[volume.restrict S] fun p ↦ CE * (1 + e p) := by
    filter_upwards [hAE] with p hp
    exact (hb p hp).2
  have hmass := relative_graph_energy_integral_le hr hCE.le inter_subset_left hE hG hEn hGE
  have hgs : r ^ 2 + ∫ p in S, g p < δg :=
    hmass.trans_lt (by
      have hh := (lt_div_iff₀ hL).1 hsmall
      simpa only [L, mul_comm] using hh)
  have hgrad := hg u hConf hz hr hr4 hball hsz hgs
  have hconf : w z ∈ G := ⟨hzA,hConf hz⟩
  have hdiff : DifferentiableWithinAt ℝ ((Prod.map (id : R2 → R2) ι) ∘ w) closedStrip z :=
    ((contMDiffOn_iff_contDiffOn.1 (hig.comp_contMDiffOn hw)).differentiableOn (by simp)) z hz
  have huni := uniqueDiffOn_closedStrip z hz
  have hDer := hread ((Prod.map (id : R2 → R2) ι) ∘ w) closedStrip z ⟨w z,hconf,rfl⟩ huni hdiff
  have hEq : EqOn (Prod.snd ∘ ((Prod.map (id : R2 → R2) ι) ∘ w))
      (ι ∘ stripMap u.map) closedStrip :=
    fun _ _ ↦ rfl
  rw [fderivWithin_congr hEq (hEq hz)] at hDer
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hDer 2
  rw [mul_pow] at hsq
  calc
    r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
        B^2 * (r ^ 2 * ‖fderivWithin ℝ ((Prod.map (id : R2 → R2) ι) ∘ w) closedStrip z‖ ^ 2) := by nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg r)]
    _ ≤ B^2 * (Cg * (r ^ 2 + ∫ p in S, g p)) := mul_le_mul_of_nonneg_left hgrad (sq_nonneg B)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass hCg) (sq_nonneg B)
      simpa only [L, mul_assoc] using hh

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.transfer_fixed_physical_graph_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.transfer_fixed_physical_graph_gradient
