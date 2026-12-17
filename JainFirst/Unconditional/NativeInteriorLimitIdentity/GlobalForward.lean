module

public import JainFirst.Unconditional.NativeInteriorLimitIdentity.ExteriorEscape
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.TailMass
public import JainFirst.Floer.NativeStripFiniteNeckCloseness
public import JainFirst.Floer.HamiltonianBreakConfinement
public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripBreakPhysicalCuts

/-! The one-component energy identity excludes escape of either
physical end and upgrades compact-body convergence to the actual
compactified-strip topology, without a replacement subsequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M} {input output : HamiltonianChord D L₀ L₁}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [BoundarylessManifold I M] in
private theorem eventually_left_value_at_escape (v : Strip D input output)
    {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, s n ≤ 0 → ∀ t : ChordInterval,
      dist (v.map (stripParameter (s n),t)) (output.val t) < η := by
  have hMap : v.map.curry chordStart = output.val := ContinuousMap.ext v.atOutput
  have hTail : Tendsto (fun r : ℝ ↦ v.map.curry (stripParameter r)) atBot (𝓝 output.val) := by
    rw [← hMap]
    exact v.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot
  obtain ⟨b,hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hTail η hη)
  filter_upwards [hs.eventually (eventually_ge_atTop (-b))] with n hn hsgn t
  rw [abs_of_nonpos hsgn] at hn
  exact (ContinuousMap.dist_apply_le_dist
    (f := v.map.curry (stripParameter (s n))) (g := output.val) t).trans_lt
      (hb _ (by linarith only [hn]))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [BoundarylessManifold I M] in
private theorem eventually_right_value_at_escape (v : Strip D input output)
    {s : ℕ → ℝ} (hs : Tendsto (fun n ↦ |s n|) atTop atTop) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, 0 ≤ s n → ∀ t : ChordInterval,
      dist (v.map (stripParameter (s n),t)) (input.val t) < η := by
  have hMap : v.map.curry chordFinish = input.val := ContinuousMap.ext v.atInput
  have hTail : Tendsto (fun r : ℝ ↦ v.map.curry (stripParameter r)) atTop (𝓝 input.val) := by
    rw [← hMap]
    exact v.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hTail η hη)
  filter_upwards [hs.eventually (eventually_ge_atTop b)] with n hn hsgn t
  rw [abs_of_nonneg hsgn] at hn
  exact (ContinuousMap.dist_apply_le_dist
    (f := v.map.curry (stripParameter (s n))) (g := input.val) t).trans_lt (hb _ hn)

/-- The actual full energy and every physical finite body mass determine
the original whole-square limit. The ends are controlled by their full
Hamiltonian chords, not by compact convergence of only the body. -/
theorem oneLevel_compactified_tendsto_of_body_energy
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hω : form.IsSymplectic)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (u : ℕ → Strip D input output) (v : Strip D input output)
    (hC : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n ↦ stripMap (u n).map) (stripMap v.map) atTop K)
    (hE : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 v.energy))
    (hMass : ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
      Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z) atTop (𝓝 (∫ z in K, v.complexDensity z))) :
    Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map) := by
  by_contra hBad
  obtain ⟨η,σ,s,t,hη,hσ,hs,hSep⟩ := exists_real_escape_of_not_compactified_tendsto u v hC hBad
  let w := u ∘ σ
  let R (n : ℕ) := |s n|
  have hEco : Tendsto (fun n ↦ (u n).energy) cofinite (𝓝 v.energy) := by
    rwa [Nat.cofinite_eq_atTop]
  obtain ⟨B,hB⟩ := hEco.bddAbove_range_of_cofinite
  have hBE (n : ℕ) : (w n).energy ≤ B := hB (mem_range_self (σ n))
  have hSmall := oneLevel_exterior_window_mass_small u v hE hMass
  have hTailL : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ r ≤ -R n,
      (w n).longitudinalWindowMass r 2 < ε := by
    intro ε hε
    obtain ⟨q,_,hq⟩ := hSmall ε hε
    filter_upwards [hσ.tendsto_atTop.eventually hq, hs.eventually (eventually_ge_atTop q)]
      with n hn hnR r hr
    have hr' : R n ≤ -r := by simpa only [neg_neg] using neg_le_neg hr
    exact hn r (hnR.trans (hr'.trans (neg_le_abs r)))
  have hTailR : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ r ≥ R n,
      (w n).longitudinalWindowMass r 2 < ε := by
    intro ε hε
    obtain ⟨q,_,hq⟩ := hSmall ε hε
    filter_upwards [hσ.tendsto_atTop.eventually hq, hs.eventually (eventually_ge_atTop q)]
      with n hn hnR r hr
    exact hn r (hnR.trans (hr.trans (le_abs_self r)))
  have hC₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hC₁ : IsClosed L₁ := (hL₁ ▸ isCompact_range hj₁.isEmbedding.continuous).isClosed
  have hWidthL := hamiltonianStrip_inverse_flow_width_of_local_mass he he' hω hj₀ hj₁ hL₀ hL₁
    w hBE (core := fun n ↦ Iic (-R n)) hTailL
  have hWidthR := hamiltonianStrip_inverse_flow_width_of_local_mass he he' hω hj₀ hj₁ hL₀ hL₁
    w hBE (core := fun n ↦ Ici (R n)) hTailR
  obtain ⟨hLeft,hRight⟩ := hamiltonianStrip_eventually_exterior_close_of_inverse_flow_width
    hω.isNondegenerate hC₀ hC₁ hDisc w (fun n ↦ stripParameter (-R n)) (fun n ↦ stripParameter (R n))
    (inverse_flow_width_on_compact_neck hω.isNondegenerate w
      (fun n ↦ Iic (-R n)) (fun n ↦ Iic (stripParameter (-R n)))
      (fun _ _ hb ↦ stripParameter_strictMono.le_iff_le.mp hb) hWidthL)
    (inverse_flow_width_on_compact_neck hω.isNondegenerate w
      (fun n ↦ Ici (R n)) (fun n ↦ Ici (stripParameter (R n)))
      (fun _ _ hb ↦ stripParameter_strictMono.le_iff_le.mp hb) hWidthR)
  have hh : 0 < η / 2 := half_pos hη
  have hClose : ∀ᶠ n in atTop,
      dist ((w n).map (stripParameter (s n),t n)) (v.map (stripParameter (s n),t n)) < η := by
    filter_upwards [hLeft (η / 2) hh, hRight (η / 2) hh,
      eventually_left_value_at_escape v hs hh, eventually_right_value_at_escape v hs hh]
      with n hnL hnR hvL hvR
    by_cases sn : s n ≤ 0
    · have hsn : s n ≤ -R n := by dsimp [R]; rw [abs_of_nonpos sn,neg_neg]
      have hr := stripParameter_strictMono.monotone hsn
      have hu := hnL _ hr (t n)
      have hv := hvL sn (t n)
      exact (dist_triangle _ (output.val (t n)) _).trans_lt (by
        rw [dist_comm (output.val (t n))]
        linarith only [hu,hv])
    · have hsn : R n ≤ s n := by dsimp [R]; rw [abs_of_nonneg (le_of_not_ge sn)]
      have hr := stripParameter_strictMono.monotone hsn
      have hu := hnR _ hr (t n)
      have hv := hvR (le_of_not_ge sn) (t n)
      exact (dist_triangle _ (input.val (t n)) _).trans_lt (by
        rw [dist_comm (input.val (t n))]
        linarith only [hu,hv])
  obtain ⟨n,hn⟩ := hClose.exists
  exact not_lt_of_ge (hSep n) hn

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_compactified_tendsto_of_body_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_compactified_tendsto_of_body_energy
