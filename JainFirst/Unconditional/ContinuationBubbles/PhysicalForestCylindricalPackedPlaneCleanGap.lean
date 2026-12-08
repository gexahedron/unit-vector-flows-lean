module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorCleanGap

/-! True interior gaps of the moving native equation. A mark mismatch
produces a positive original interior probe; a fixed clean ring on
that same original affine lens contradicts the charge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000

local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {a : ℕ → ℝ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- The actual moving gap's two marks agree when each proposed strict
middle width has a further strict original selection on which the one
fixed off-zero ring has vanishing original density. The outer width
need only give genuine open strip clearance; it is not assumed to be
exactly the distance to a strip edge. -/
theorem physical_packed_plane_interior_marks_eq_of_original_clean_ring_mass
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u σ a (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ a n) closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hε : ∀ n,0 < ε n) (hρ : ∀ n,0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow ε ρ) (hClear : ∀ᶠ n in atTop,ball (c n) (ρ n) ⊆ OpenC)
    {x y : M}
    (hRays : NativePackedPlaneInteriorRays (selectedBubbleWindowMap u σ a) c ε ρ K x y)
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (ε ∘ τ) d → RadialBelow d (ρ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in planeRescale (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing,
          selectedShiftedBubbleDensity u σ a (τ (κ n)) z) atTop (𝓝 0)) : x = y := by
  by_contra hm
  obtain ⟨V⟩ := native_packed_plane_open_windows_of_selected_graph hData hConf hc hρ₀ hClear
  let w := selectedBubbleWindowMap u σ a
  let f := selectedShiftedBubbleDensity u σ a
  have hWide (t : ℝ) (_ht : 0 < t) (b : ℝ) (hb : b ∈ Ioo (0:ℝ) (1/4)) : ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c n) (ε n*t/4) (4*(ρ n*b))
      ∃ U : Set R2, IsOpen U ∧ U ⊆ closedBall q 1 ∧ ContMDiffOn IR I 3 (w n) U ∧
        MapsTo (w n) U K ∧ MapsTo L T U ∧ (∀ z ∈ U,LocalContinuationEquation D' (w n) z) ∧
        IntegrableOn (localContinuationDensity D' (w n) ∘ L) T := by
    filter_upwards [V.outer] with n hn
    let T := interiorNeckAnnulus (c n) (ε n*t/4) (4*(ρ n*b))
    have hT : MapsTo L T (V.win n) := by
      intro z hz
      apply hn
      change dist z (c n) < ρ n
      rw [dist_eq_norm]
      nlinarith [hz.2,mul_pos (hρ n) (show (0:ℝ) < 1-4*b by linarith [hb.2])]
    refine ⟨V.win n,V.isOpen n,(V.localStrip n).trans (inter_subset_right.trans ball_subset_closedBall),
      (V.smooth n).of_le (by simp),V.confined n,hT,V.equation n,?_⟩
    exact (selected_shifted_bubble_density_control u σ a n).1.integrableOn.congr_fun
      (fun z hz ↦ V.density n z (hT hz)) (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
  obtain ⟨rParent,hrParent,hP⟩ := hRays.outer
  obtain ⟨rChild,hC⟩ := hRays.inner
  obtain ⟨δ,hδ,τ,z,hτ,_hZ,_hZL,hD,hD₀,hSmall,hLarge,hPay⟩ :=
    exists_intermediate_original_neck_probe_of_attach_mismatch hω D' he hei (isCompact_closedBall q 1)
      hK (mem_closedBall_self zero_le_one) hRays.marks.1 hRays.marks.2 hc hε hρ hε₀ hρ₀ hRatio
      (show (0:ℝ) < 1/4 by norm_num) hWide hRays.parent_mem hRays.child_mem
      hRays.parent_limit hRays.child_limit hrParent hP hC hm
  let d (n : ℕ) := ‖z n-c (τ n)‖
  obtain ⟨κ,hκ,hZero⟩ := hClean τ d hτ hD hD₀ hSmall hLarge
  let R (n : ℕ) := planeRescale (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing
  have hRWindow := interior_neck_lens_compact_eventually_in_outer_ball (c := c ∘ τ)
    hD (fun n ↦ hρ (τ n)) hLarge (show (0:ℝ) < 1 by norm_num) nativeInteriorProbeRing_compact
  have hSupport : ∀ᶠ n in atTop, MapsTo L (R n) (V.win (τ (κ n))) := by
    filter_upwards [hκ.tendsto_atTop.eventually hRWindow,(hτ.comp hκ).tendsto_atTop.eventually V.outer]
      with n hR hV q hq
    obtain ⟨t,ht,rfl⟩ := hq
    exact hV (by simpa only [one_mul,Function.comp_apply] using hR ht)
  have hMass : ∀ᶠ n in atTop, δ ≤ ∫ x in R n,f (τ (κ n)) x := by
    filter_upwards [hSupport] with n hn
    let T := ball (z (κ n)) (d (κ n)/4)
    have hTR : T ⊆ R n := native_interior_probe_subset_fixed_rescaled_ring (hD (κ n))
    have hPay' : δ ≤ ∫ t in T,f (τ (κ n)) t := (hPay (κ n)).trans_eq
      (setIntegral_congr_fun measurableSet_ball (fun t ht ↦ V.density _ _ (hn (hTR ht)))).symm
    exact hPay'.trans (setIntegral_mono_set
      (selected_shifted_bubble_density_control u σ a (τ (κ n))).1.integrableOn
      (Eventually.of_forall (selected_shifted_bubble_density_control u σ a (τ (κ n))).2.1)
      hTR.eventuallySubset)
  obtain ⟨n,hn,hn'⟩ := (hMass.and (hZero.eventually (Iio_mem_nhds hδ))).exists
  exact (not_lt_of_ge hn) hn'

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_interior_marks_eq_of_original_clean_ring_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_packed_plane_interior_marks_eq_of_original_clean_ring_mass
