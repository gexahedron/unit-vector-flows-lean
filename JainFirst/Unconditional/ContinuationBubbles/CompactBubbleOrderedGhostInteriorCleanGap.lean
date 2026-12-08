module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorStrictDiagonal
public import JainFirst.Unconditional.ContinuationBubbles.FootprintBudget
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonTransfer

/-! True interior gaps: one fixed compact annular footprint away
from the collapsed centre rejects every strictly intermediate charge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage StableExtraction Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

/-- A fixed compact interior test in the literal normalized lens, far
from its collapsed centre 0. -/
def nativeInteriorProbeRing : Set ℂ := closedBall 0 (3/2) \ ball 0 (1/2)

theorem nativeInteriorProbeRing_compact : IsCompact nativeInteriorProbeRing :=
  (isCompact_closedBall _ _).diff isOpen_ball

theorem nativeInteriorProbeRing_off_zero : Disjoint nativeInteriorProbeRing ({(0 : ℂ)} : Set ℂ) := by
  apply Set.disjoint_left.2
  intro q hq hz
  have he : q = 0 := mem_singleton_iff.1 hz
  exact hq.2 (he.symm ▸ mem_ball_self (show (0 : ℝ) < 1/2 by norm_num))

/-- A true interior charged ball is far from the collapsed centre in
its own actual middle scale. The entire original ball is retained. -/
theorem native_interior_probe_subset_fixed_rescaled_ring
    {c z : ℂ} (hd : 0 < ‖z-c‖) :
    ball z (‖z-c‖/4) ⊆ planeRescale c ‖z-c‖ '' nativeInteriorProbeRing := by
  intro w hw
  let d := ‖z-c‖
  let q := (w-c)/(d : ℂ)
  have hwd : ‖w-z‖ ≤ d/2 := by
    have hb : ‖w-z‖ < d/4 := by simpa only [dist_eq_norm] using mem_ball.1 hw
    linarith
  have hlo : d/2 ≤ ‖w-c‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub z w c
    rw [norm_sub_rev z w] at h
    change d ≤ ‖w-z‖ + ‖w-c‖ at h
    linarith
  have hhi : ‖w-c‖ ≤ (3/2)*d := by
    have h := norm_sub_le_norm_sub_add_norm_sub w z c
    change ‖w-c‖ ≤ ‖w-z‖ + d at h
    linarith
  have hQn : ‖q‖ = ‖w-c‖/d := by
    dsimp [q]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have hQ : q ∈ nativeInteriorProbeRing := by
    refine ⟨mem_closedBall_zero_iff.2 (hQn.symm ▸ (div_le_iff₀ hd).2 hhi),?_⟩
    intro h
    have h' := mem_ball_zero_iff.1 h
    rw [hQn] at h'
    have hMul : (1/2 : ℝ)*d ≤ ‖w-c‖ := by linarith only [hlo]
    exact (not_lt_of_ge ((le_div_iff₀ hd).2 hMul)) h'
  refine ⟨q,hQ,?_⟩
  change planeRescale c d q = w
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  simp only [planeRescale,Complex.real_smul,q]
  rw [mul_comm (d : ℂ),div_mul_cancel₀ _ hdC]
  abel

/-- The selected original horizontal clock translates the compact
middle lens without any change of physical shape or scale. -/
theorem original_neck_probe_rescaled_ring_eq_physical_footprint (s : ℝ) (c : ℂ) (d : ℝ) :
    originalNeckProbeFootprint L s (planeRescale c d '' nativeInteriorProbeRing) =
      physicalBubbleFootprint (c+(s:ℂ)) d nativeInteriorProbeRing := by
  unfold originalNeckProbeFootprint physicalBubbleFootprint affineFootprint
  simp only [image_image,planeRescale,Complex.real_smul]
  apply congrArg (fun f : ℂ → ℝ × ℝ ↦ f '' nativeInteriorProbeRing)
  funext z
  have hs : L (s:ℂ) = (s,0) := by ext <;> simp [Complex.equivRealProdCLM_apply]
  rw [← hs,← map_add]
  congr 1
  abel

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- Adjacent genuine interior marks agree once each candidate strict
middle width has a further original same-clock selection on which
the one fixed compact off-zero test has zero limit mass. This is the
step after actual maximality rejects unrepresented middle lenses. -/
theorem compact_interior_neck_marks_equal_of_original_clean_ring_mass
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {p : R2} (hData : CompactBubbleLocalDatum u σ s D' p) {x y : X}
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ OpenC)
    {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (L (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (L (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint
          (c (τ (κ n))+(s (τ (κ n)):ℂ)) (d (κ n)) nativeInteriorProbeRing,
          continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q) atTop (𝓝 0)) : x = y := by
  rcases compact_selected_interior_mark_or_strict_diagonal_charge u σ s D' hData
    hc hε hρ hε₀ hρ₀ hRatio hClear hParent hChild hrParent hOut hIn with h | h
  · exact h
  · exfalso
    obtain ⟨δ,hδ,τ,z,d,hτ,_,hD,hD₀,hSmall,hLarge,hPay⟩ := h
    obtain ⟨κ,hκ,hZero⟩ := hClean τ d hτ (fun n ↦ (hD n).2) hD₀ hSmall hLarge
    let Q (n : ℕ) := physicalBubbleFootprint
      (c (τ (κ n))+(s (τ (κ n)):ℂ)) (d (κ n)) nativeInteriorProbeRing
    have hQm (n : ℕ) : MeasurableSet (Q n) :=
      (physicalBubbleFootprint_isCompact nativeInteriorProbeRing_compact _ _).measurableSet
    have hWide := interior_neck_lens_compact_eventually_in_outer_ball (c := c ∘ τ)
      (fun n ↦ (hD n).2) (fun n ↦ hρ (τ n)) hLarge (show (0:ℝ) < 1 by norm_num)
      nativeInteriorProbeRing_compact
    have hStrip : ∀ᶠ n in atTop, Q n ⊆ closedStrip := by
      filter_upwards [(hτ.comp hκ).tendsto_atTop.eventually hClear,hκ.tendsto_atTop.eventually hWide] with n hn hTest
      change physicalBubbleFootprint (c (τ (κ n))+(s (τ (κ n)):ℂ)) (d (κ n)) _ ⊆ closedStrip
      rw [← original_neck_probe_rescaled_ring_eq_physical_footprint]
      apply originalNeckProbeFootprint_subset
      rintro _ ⟨a,ha,rfl⟩
      exact Ioo_subset_Icc_self (hn (by simpa only [Function.comp_apply,one_mul] using hTest ha))
    have hMass : ∀ᶠ n in atTop, δ ≤ ∫ q in Q n, continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hPay] with n hn hPayN
      have hSub : originalNeckProbeFootprint L (s (τ (κ n))) (ball (z (κ n)) (d (κ n)/4)) ⊆ Q n := by
        change _ ⊆ physicalBubbleFootprint (c (τ (κ n))+(s (τ (κ n)):ℂ)) (d (κ n)) _
        rw [← original_neck_probe_rescaled_ring_eq_physical_footprint]
        apply image_mono
        rw [(hD (κ n)).1]
        exact native_interior_probe_subset_fixed_rescaled_ring ((hD (κ n)).1 ▸ (hD (κ n)).2)
      have hNonneg : ∀ᵐ q ∂volume.restrict (Q n), 0 ≤ continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q := by
        filter_upwards [ae_restrict_mem (hQm n),ae_restrict_of_ae (closedStrip_ae_le_openStrip hn)]
          with q hq hO
        exact (u ((σ ∘ τ ∘ κ) n)).density_nonneg (hO hq)
      exact hPayN.2.trans (setIntegral_mono_set
        ((continuationDensity_integrable_closed (u ((σ ∘ τ ∘ κ) n))).mono_set hn)
        hNonneg hSub.eventuallySubset)
    obtain ⟨n,hn,hn'⟩ := (hMass.and (hZero.eventually (Iio_mem_nhds hδ))).exists
    exact (not_lt_of_ge hn) hn'

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeInteriorProbeRing_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeInteriorProbeRing_compact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_interior_probe_subset_fixed_rescaled_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_interior_probe_subset_fixed_rescaled_ring

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_interior_neck_marks_equal_of_original_clean_ring_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_interior_neck_marks_equal_of_original_clean_ring_mass
