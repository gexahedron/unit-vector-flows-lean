module

public import JainFirst.NativeStripNoNeckAction
public import JainFirst.StripLevelsEnergy
import all JainFirst.StripCompactnessEnergy
import all JainFirst.Floer.Strip
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A fully confined native strip with bounded cut derivatives has zero energy -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "T" => Icc (0 : ℝ) 1
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} (P : StripData form) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Two shrinking cut values and bounded cut jets suffice for exact vanishing
of the native energy of an entire strip in a simultaneous Darboux chart. -/
theorem hamiltonianStrip_energy_eq_zero_of_bounded_cut
    (hω : form.IsSymplectic) {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hForm : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {Q₀ Q₁ : Submodule ℝ V} (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁)
    (u : Strip P input output)
    (hmap : MapsTo (stripMap (chordFlowStraightenedStrip hω u).map) closedStrip ψ.source)
    (hval : ∀ ε > (0 : ℝ), let w := ψ ∘ stripMap (chordFlowStraightenedStrip hω u).map
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, ‖w (s, t)‖ < ε) ∧
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, ‖w (s, t)‖ < ε))
    {B : ℝ} (hB : 0 ≤ B)
    (hder : ∀ {a b : ℝ}, a < b → ∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T,
      ‖fderivWithin ℝ (ψ ∘ stripMap (chordFlowStraightenedStrip hω u).map)
        (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ B) :
    u.energy = 0 := by
  let R (n : ℕ) := (n : ℝ) + 1
  let N (n : ℕ) := Icc (-R n) (R n) ×ˢ T
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hRbot : Tendsto (fun n ↦ -R n) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hRtop
  have hN : (⋃ n, N n) = closedStrip := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.1 hz
      exact hn.2
    intro hz
    obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
    have hr : |z.1| ≤ R n := hn.le.trans (le_add_of_nonneg_right zero_le_one)
    exact mem_iUnion.2 ⟨n, (abs_le.1 hr), hz⟩
  have hStrip : closedStrip = (univ : Set ℝ) ×ˢ T := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩
  have hμ : (volume : Measure (ℝ × ℝ)).restrict closedStrip = volume.restrict openStrip := by
    rw [hStrip, restrict_openStrip_eq_closedStrip]
  have hInt : IntegrableOn (stripDensity P u.map) closedStrip := by
    rw [IntegrableOn, hμ]
    exact u.finiteEnergy
  have hExhaust : Tendsto (fun n ↦ ∫ z in N n, stripDensity P u.map z) atTop (𝓝 u.energy) := by
    have hMono : Monotone N := by
      intro m n hmn
      have hmn' : R m ≤ R n := add_le_add_left (Nat.cast_le.2 hmn) _
      exact prod_mono (Icc_subset_Icc (neg_le_neg hmn') hmn') Subset.rfl
    have h := tendsto_setIntegral_of_monotone (fun n ↦ measurableSet_Icc.prod measurableSet_Icc)
      hMono (hN.symm ▸ hInt)
    rwa [hN, hμ] at h
  have hZero : Tendsto (fun n ↦ ∫ z in N n, stripDensity P u.map z) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let S := ‖σ.toBilinForm.toContinuousBilinearMap‖
    let q := ε / (1 + S * B)
    have hS : 0 ≤ S := norm_nonneg σ.toBilinForm.toContinuousBilinearMap
    have hden : 0 < 1 + S * B := by positivity
    have hq : 0 < q := div_pos hε hden
    have hqB : S * q * B < ε := by
      calc
        _ = (S * B) * q := by ring
        _ < (1 + S * B) * q := mul_lt_mul_of_pos_right (by linarith) hq
        _ = ε := by dsimp only [q]; field_simp
    have h := hval q hq
    filter_upwards [hRbot.eventually h.1, hRtop.eventually h.2] with n hn₁ hn₂
    rw [Real.dist_eq, sub_zero]
    have hab : -R n < R n := neg_lt_self (hR n)
    refine (abs_hamiltonianStrip_neck_mass_le_cut_product P hω ψ hForm hQ₀ hQ₁ hψ₀ hψ₁
      u hab hq.le (hmap.mono_left (show N n ⊆ closedStrip from fun _ hz ↦ hz.2)) ?_).trans_lt hqB
    intro s hs t ht
    refine ⟨?_, hder hab s hs t ht⟩
    rcases Set.mem_insert_iff.1 hs with rfl | heq
    · exact (hn₁ t ht).le
    rw [mem_singleton_iff.1 heq]
    exact (hn₂ t ht).le
  exact tendsto_nhds_unique hExhaust hZero

end JainFirst.Floer.V4
