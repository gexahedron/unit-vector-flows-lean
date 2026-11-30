module

public import JainFirst.StripLevelsGeometric
public import JainFirst.ChordFlowConcentrationDensity
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.StripLevelsNeck
import all JainFirst.StripEnergyClass
import all JainFirst.Floer.Strip

/-! # No neck energy from small cut values and bounded actual cut jets -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "T" => Icc (0 : ℝ) 1
local notation "Tᵒ" => Ioo (0 : ℝ) 1

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The action bound uses the product of the actual value and derivative
bounds. A fixed derivative bound suffices when the value at the cut shrinks. -/
theorem abs_sliceAction_le_product {σ : SymplecticForm V} {u : ℝ × ℝ → V}
    {a b s c B : ℝ} (hs : s ∈ Icc a b) (hc : 0 ≤ c)
    (hu : ContDiffOn ℝ 1 u (Icc a b ×ˢ T))
    (hval : ∀ t ∈ T, ‖u (s, t)‖ ≤ c)
    (hder : ∀ t ∈ T, ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ B) :
    |stripSliceAction σ (fun t ↦ u (s, t))| ≤
      ‖σ.toBilinForm.toContinuousBilinearMap‖ * c * B / 2 := by
  let F := σ.toBilinForm.toContinuousBilinearMap
  have h (t : ℝ) (ht : t ∈ Tᵒ) :
      ‖σ (u (s, t)) (deriv (fun r ↦ u (s, r)) t)‖ ≤ ‖F‖ * c * B := by
    rw [neckSlice_deriv_eq_within hs hu ht]
    change ‖F _ _‖ ≤ _
    have hF : 0 ≤ ‖F‖ := norm_nonneg F
    exact (F.le_opNorm₂ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hval t (Ioo_subset_Icc_self ht)) hF)
      (hder t (Ioo_subset_Icc_self ht)) (norm_nonneg _) (mul_nonneg hF hc))
  have hi := norm_setIntegral_le_of_norm_le_const_ae
    (μ := (volume : Measure ℝ)) (f := fun t ↦ σ (u (s, t)) (deriv (fun r ↦ u (s, r)) t))
    (C := ‖F‖ * c * B) (by simp : volume Tᵒ < ⊤)
    (ae_restrict_of_forall_mem measurableSet_Ioo h)
  simp only [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, mul_one, Real.norm_eq_abs] at hi
  rw [stripSliceAction, integral_Icc_eq_integral_Ioo, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2)]
  dsimp only [F] at hi
  linarith

/-- Stokes bounds the original neck area by the product of a small cut
radius and a bounded time derivative. The bound is independent of length. -/
theorem abs_neckAreaWithin_le_cut_product {σ : SymplecticForm V} {u : ℝ × ℝ → V}
    {L₀ L₁ : Submodule ℝ V} {a b c B : ℝ} (hab : a < b) (hc : 0 ≤ c)
    (hu : ContDiffOn ℝ 2 u (Icc a b ×ˢ T))
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀)
    (hu₁ : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁)
    (hcut : ∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T, ‖u (s, t)‖ ≤ c ∧
      ‖fderivWithin ℝ u (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ B) :
    |∫ z in Icc a b ×ˢ T, neckAreaWithin σ u a b z| ≤
      ‖σ.toBilinForm.toContinuousBilinearMap‖ * c * B := by
  rw [integral_neckAreaWithin_eq_sliceAction_sub hab hu hL₀ hL₁ hu₀ hu₁]
  have hb := abs_sliceAction_le_product (σ := σ) (right_mem_Icc.2 hab.le) hc
    (hu.of_le (by norm_num)) (fun t ht ↦ (hcut b (by simp) t ht).1)
    (fun t ht ↦ (hcut b (by simp) t ht).2)
  have ha := abs_sliceAction_le_product (σ := σ) (left_mem_Icc.2 hab.le) hc
    (hu.of_le (by norm_num)) (fun t ht ↦ (hcut a (by simp) t ht).1)
    (fun t ht ↦ (hcut a (by simp) t ht).2)
  exact (abs_sub _ _).trans (by linarith)

end JainFirst.StripCompactness

namespace JainFirst.Floer.V4

open StripCompactness

local notation "T" => Icc (0 : ℝ) 1
local notation "Tᵒ" => Ioo (0 : ℝ) 1
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} (P : StripData form) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- A straightened native rectangle in a simultaneous Darboux chart has
physical Floer mass bounded by its cut radius times its cut derivative bound. -/
theorem abs_hamiltonianStrip_neck_mass_le_cut_product
    (hω : form.IsSymplectic) {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {Q₀ Q₁ : Submodule ℝ V} (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁)
    (u : Strip P input output) {a b q B : ℝ} (hab : a < b) (hq : 0 ≤ q)
    (hmap : MapsTo (stripMap (chordFlowStraightenedStrip hω u).map)
      (Icc a b ×ˢ T) ψ.source)
    (hcut : ∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T,
      let w := ψ ∘ stripMap (chordFlowStraightenedStrip hω u).map
      ‖w (s, t)‖ ≤ q ∧ ‖fderivWithin ℝ w (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ B) :
    |∫ z in Icc a b ×ˢ T, stripDensity P u.map z| ≤
      ‖σ.toBilinForm.toContinuousBilinearMap‖ * q * B := by
  let Q := Icc a b ×ˢ T
  let Qopen := Ioo a b ×ˢ Tᵒ
  let v' := chordFlowStraightenedStrip hω u
  let v := stripMap v'.map
  let w := ψ ∘ v
  have hS : ContMDiffOn IR I 2 v ((univ : Set ℝ) ×ˢ T) :=
    (v'.smooth.mono (show (univ : Set ℝ) ×ˢ T ⊆ closedStrip from fun _ h ↦ h.2)).of_le (by simp)
  have hQ : Qopen ⊆ Q := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  obtain ⟨hW, hArea⟩ := neck_in_symplectic_chart ψ hform hab hS hmap
  have hm₀ (s : ℝ) (hs : s ∈ Icc a b) : w (s, 0) ∈ Q₀ := by
    apply (hψ₀.apply_mem_iff (hmap ⟨hs, ⟨le_rfl, zero_le_one⟩⟩)).2
    change v'.map (stripParameter s, chordParameter 0) ∈ L₀
    simpa only [show chordParameter 0 = chordStart from projIcc_of_mem zero_le_one
      chordStart.property] using v'.atLower (stripParameter s)
  have hm₁ (s : ℝ) (hs : s ∈ Icc a b) : w (s, 1) ∈ Q₁ := by
    apply (hψ₁.apply_mem_iff (hmap ⟨hs, ⟨zero_le_one, le_rfl⟩⟩)).2
    change v'.map (stripParameter s, chordParameter 1) ∈ chordFlow P 0 1 ⁻¹' L₁
    simpa only [show chordParameter 1 = chordFinish from projIcc_of_mem zero_le_one
      chordFinish.property] using v'.atUpper (stripParameter s)
  have hEq (z : ℝ × ℝ) (hz : z ∈ Qopen) :
      stripDensity P u.map z = neckAreaWithin σ w a b z := by
    rw [← hArea z (hQ hz)]
    have hnear : (univ ×ˢ T : Set (ℝ × ℝ)) ∈ 𝓝 z :=
      prod_mem_nhds univ_mem (Icc_mem_nhds hz.2.1 hz.2.2)
    have hd : mfderivWithin IR I v (univ ×ˢ T) z = mfderiv IR I v z :=
      mfderivWithin_of_mem_nhds hnear
    rw [stripSymplecticAreaDensity, ← SmoothBundleForm.eval₂_apply]
    change _ = form.eval₂ (v z) (mfderivWithin IR I v (univ ×ˢ T) z (1, 0))
      (mfderivWithin IR I v (univ ×ˢ T) z (0, 1))
    rw [hd]
    exact (chordFlowStraightenedMap_density P hω u hz.2).symm
  have hμ : (volume : Measure (ℝ × ℝ)).restrict Q = volume.restrict Qopen := by
    change volume.restrict (Icc a b ×ˢ T) =
      volume.restrict (Ioo a b ×ˢ Tᵒ)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Icc, restrict_Ioo_eq_restrict_Icc]
  have hm : (∫ z in Q, stripDensity P u.map z) = ∫ z in Q, neckAreaWithin σ w a b z := by
    rw [hμ]
    exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hEq
  rw [hm]
  exact abs_neckAreaWithin_le_cut_product hab hq hW hQ₀ hQ₁ hm₀ hm₁ hcut

/-- For the actual original pair, a straightened neck confined in one
simultaneous Darboux chart loses no geometric Floer energy when its cut
values shrink and their time derivatives are bounded. -/
theorem tendsto_hamiltonianStrip_neck_energy_zero_of_cut_product
    (hω : form.IsSymplectic) {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {Q₀ Q₁ : Submodule ℝ V} (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁)
    (u : ℕ → Strip P input output) (a b : ℕ → ℝ) {q : ℕ → ℝ} {B : ℝ}
    (hlim : Tendsto q atTop (𝓝 0))
    (hneck : ∀ᶠ n in atTop,
      let Q := Icc (a n) (b n) ×ˢ T
      let v := stripMap (chordFlowStraightenedStrip hω (u n)).map
      let w := ψ ∘ v
      a n < b n ∧ 0 ≤ q n ∧ MapsTo v Q ψ.source ∧
      ∀ s ∈ ({a n, b n} : Set ℝ), ∀ t ∈ T, ‖w (s, t)‖ ≤ q n ∧
        ‖fderivWithin ℝ w Q (s, t) (0, 1)‖ ≤ B) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T, stripDensity P (u n).map z)
      atTop (𝓝 0) := by
  have hb : Tendsto (fun n ↦ ‖σ.toBilinForm.toContinuousBilinearMap‖ * q n * B)
      atTop (𝓝 0) := by simpa using (hlim.const_mul ‖σ.toBilinForm.toContinuousBilinearMap‖).mul_const B
  apply squeeze_zero_norm' _ hb
  filter_upwards [hneck] with n hn
  rcases hn with ⟨hab, hq, hmap, hcut⟩
  rw [Real.norm_eq_abs]
  exact abs_hamiltonianStrip_neck_mass_le_cut_product P hω ψ hform hQ₀ hQ₁ hψ₀ hψ₁
    (u n) hab hq hmap hcut


end JainFirst.Floer.V4
