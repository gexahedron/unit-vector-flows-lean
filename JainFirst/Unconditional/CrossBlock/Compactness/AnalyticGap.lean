module

public import JainFirst.NativeStripNoNeckAction
public import JainFirst.StripLevelsGeometric
public import JainFirst.NativeStripChartGradient
public import JainFirst.NativeStripGlobalConfinement
public import JainFirst.NativeStripLimitChords
public import JainFirst.StripCompactnessHamiltonianEnergy
public import JainFirst.StripEndscDarboux
public import JainFirst.StripIntersection
public import JainFirst.Unconditional.CrossBlock.Compactness.Necks
public import JainFirst.Unconditional.CrossBlock.Compactness.NeckMatching
import all JainFirst.StripCompactnessEnergy
import all JainFirst.StripLevelsNeck
import all JainFirst.StripEnergyClass
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The confined analytic energy gap

Package P7 (third file) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Zero-Hamiltonian copies of

* `abs_hamiltonianStrip_neck_mass_le_cut_product` (`JainFirst/NativeStripNoNeckAction.lean:95`),
* `hamiltonianStrip_energy_eq_zero_of_bounded_cut` (`JainFirst/NativeStripBoundedCutEnergy.lean:33`),
* `straightened_chart_values_shrink`, `eventually_hamiltonianStrip_stationary_of_all_windows_small`,
  `exists_hamiltonianStrip_analytic_energyGap_at_chords` and `exists_hamiltonianStrip_analytic_energyGap`
  (`JainFirst/NativeStripAnalyticEnergyGap.lean:61`, `:105`, `:216`, `:250`)

for strips with values in a compact set `K` of a target which need not be compact, with closed labels whose
carriers need not be compact, and finitely many transverse intersections in `K`.

Changes against the base proofs:

* zero Hamiltonian: the moving frame is the identity, so the straightened strips are the actual strips, the moved
  upper label `chordFlow P 0 1 ⁻¹' L₁` is `L₁`, the straightened density identity
  (`chordFlowStraightenedMap_density`) is the zero-Hamiltonian identity `stripDensity_eq_area_confined` below, chords
  are constant at their initial points (`Native.Gluing.chord_constant_of_zeroHamiltonian`), and the simultaneous
  Darboux chart at the output chord is `exists_stripEndDarbouxChart` (StripEndscDarboux:133) for the transverse pair
  `j₀`, `j₁`, in place of `exists_chordFlow_endDarbouxChart`; the chord-flow nondegeneracy `NondegeneratePair` is
  replaced by the transversality hypothesis `hT`;
* the slice and gradient controls are the confined ones (`Necks.lean`);
* the global confinement lemma `whole_strip_tendsto_of_slice_width_atOutput`, which needs a compact lower support, is
  applied to the compact `L₀ ∩ K` and the closed `L₁` (the discreteness of `L₀ ∩ L₁` comes from transversality,
  `isDiscrete_range_inter_of_transverse_embeddings`);
* the compact chart window `closedBall p (R / 2)` of the base (compact because the target is) is replaced by
  `closedBall p (R / 2) ∩ K`, which contains the whole strip eventually since the strip takes values in `K`;
* the final gap is the minimum over the finitely many pairs of chords whose (common constant) values lie in `K`:
  such chords correspond injectively to points of `L₀ ∩ L₁ ∩ K`, a compact discrete set; a strip with values in `K`
  has both chords of this kind. The finiteness of all chords (`hFinite`) is not needed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local notation "T" => Icc (0 : ℝ) 1
local notation "Tᵒ" => Ioo (0 : ℝ) 1
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

section NoNeck

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {P : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord P L₀ L₁}

/-- For zero Hamiltonian, the geometric density of a strip is its symplectic area density on the open strip. -/
theorem stripDensity_eq_area_confined (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (u : Floer.Strip P input output) {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity P u.map z = stripSymplecticAreaDensity form (stripMap u.map) z := by
  have hS : (univ ×ˢ Icc (0 : ℝ) 1) ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ ⟨mem_univ _, Ioo_subset_Icc_self h⟩)
  have hm := mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)
    (f := stripMap u.map) hS
  have hzero : (fun x ↦ P.hamiltonian (z.2, x)) = fun _ ↦ 0 := funext (hH z.2)
  rw [stripSymplecticAreaDensity, stripDensity, stripTimeDerivative, hzero,
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero, SmoothBundleForm.eval₂_apply]
  exact (congrArg (fun A : (ℝ × ℝ) →L[ℝ] TangentSpace I (stripMap u.map z) ↦
    form.val (stripMap u.map z) ![A (1, 0), A (0, 1)]) hm).symm

/-- **Zero-Hamiltonian neck mass bound.** Copy of `abs_hamiltonianStrip_neck_mass_le_cut_product` for zero
Hamiltonian (no straightening): a strip rectangle in a simultaneous Darboux chart has physical Floer mass bounded by
its cut radius times its cut derivative bound. -/
theorem abs_strip_neck_mass_le_cut_product_confined (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {Q₀ Q₁ : Submodule ℝ V} (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    (u : Floer.Strip P input output) {a b q B : ℝ} (hab : a < b) (hq : 0 ≤ q)
    (hmap : MapsTo (stripMap u.map) (Icc a b ×ˢ T) ψ.source)
    (hcut : ∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T,
      let w := ψ ∘ stripMap u.map
      ‖w (s, t)‖ ≤ q ∧ ‖fderivWithin ℝ w (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ B) :
    |∫ z in Icc a b ×ˢ T, stripDensity P u.map z| ≤
      ‖σ.toBilinForm.toContinuousBilinearMap‖ * q * B := by
  let Q := Icc a b ×ˢ T
  let Qopen := Ioo a b ×ˢ Tᵒ
  let v := stripMap u.map
  let w := ψ ∘ v
  have hS : ContMDiffOn IR I 2 v ((univ : Set ℝ) ×ˢ T) :=
    (u.smooth.mono (show (univ : Set ℝ) ×ˢ T ⊆ closedStrip from fun _ h ↦ h.2)).of_le (by simp)
  have hQ : Qopen ⊆ Q := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  obtain ⟨hW, hArea⟩ := neck_in_symplectic_chart ψ hform hab hS hmap
  have hm₀ (s : ℝ) (hs : s ∈ Icc a b) : w (s, 0) ∈ Q₀ := by
    apply (hψ₀.apply_mem_iff (hmap ⟨hs, ⟨le_rfl, zero_le_one⟩⟩)).2
    change u.map (stripParameter s, chordParameter 0) ∈ L₀
    simpa only [show chordParameter 0 = chordStart from projIcc_of_mem zero_le_one
      chordStart.property] using u.atLower (stripParameter s)
  have hm₁ (s : ℝ) (hs : s ∈ Icc a b) : w (s, 1) ∈ Q₁ := by
    apply (hψ₁.apply_mem_iff (hmap ⟨hs, ⟨zero_le_one, le_rfl⟩⟩)).2
    change u.map (stripParameter s, chordParameter 1) ∈ L₁
    simpa only [show chordParameter 1 = chordFinish from projIcc_of_mem zero_le_one
      chordFinish.property] using u.atUpper (stripParameter s)
  have hEq (z : ℝ × ℝ) (hz : z ∈ Qopen) :
      stripDensity P u.map z = neckAreaWithin σ w a b z := by
    rw [← hArea z (hQ hz)]
    exact stripDensity_eq_area_confined hH u hz.2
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

/-- **Zero-Hamiltonian bounded-cut energy.** Copy of `hamiltonianStrip_energy_eq_zero_of_bounded_cut` for zero
Hamiltonian (no straightening): a strip confined in one simultaneous Darboux chart whose cut values shrink at both
ends and whose cut time derivatives are bounded has zero energy. -/
theorem strip_energy_eq_zero_of_bounded_cut_confined (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hForm : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {Q₀ Q₁ : Submodule ℝ V} (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    (u : Floer.Strip P input output)
    (hmap : MapsTo (stripMap u.map) closedStrip ψ.source)
    (hval : ∀ ε > (0 : ℝ), let w := ψ ∘ stripMap u.map
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, ‖w (s, t)‖ < ε) ∧
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, ‖w (s, t)‖ < ε))
    {B : ℝ} (hB : 0 ≤ B)
    (hder : ∀ {a b : ℝ}, a < b → ∀ s ∈ ({a, b} : Set ℝ), ∀ t ∈ T,
      ‖fderivWithin ℝ (ψ ∘ stripMap u.map) (Icc a b ×ˢ T) (s, t) (0, 1)‖ ≤ B) :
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
    refine (abs_strip_neck_mass_le_cut_product_confined hH ψ hForm hQ₀ hQ₁ hψ₀ hψ₁
      u hab hq.le (hmap.mono_left (show N n ⊆ closedStrip from fun _ hz ↦ hz.2)) ?_).trans_lt hqB
    intro s hs t ht
    refine ⟨?_, hder hab s hs t ht⟩
    rcases Set.mem_insert_iff.1 hs with rfl | heq
    · exact (hn₁ t ht).le
    rw [mem_singleton_iff.1 heq]
    exact (hn₂ t ht).le
  exact tendsto_nhds_unique hExhaust hZero

end NoNeck

section Gap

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Zero-Hamiltonian copy of the private base lemma `straightened_chart_values_shrink`: a strip whose two chords
start at the centre of a chart has chart values shrinking uniformly at both ends. -/
private theorem chart_values_shrink_confined
    {A : Floer.StripData form} {X Y : Set M} {g h : Floer.HamiltonianChord A X Y}
    (hH : ∀ t x, A.hamiltonian (t, x) = 0) (u : Floer.Strip A g h)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (p : M) (hp : p ∈ ψ.source) (hCenter : ψ p = 0)
    (hg : g.val chordStart = p) (hh : h.val chordStart = p) :
    ∀ ε > (0 : ℝ), let w := ψ ∘ stripMap u.map
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, ‖w (s, t)‖ < ε) ∧
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, ‖w (s, t)‖ < ε) := by
  intro ε hε
  have hψcont := ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hp)
  have hevent : ∀ᶠ x : M in 𝓝 p, ψ x ∈ ball 0 ε := by
    have hb : ball (0 : V) ε ∈ 𝓝 (ψ p) := hCenter.symm ▸ Metric.ball_mem_nhds 0 hε
    exact hψcont.tendsto.eventually hb
  obtain ⟨δ, hδ, hnear⟩ := Metric.mem_nhds_iff.1 hevent
  let f := ContinuousMap.const ChordInterval p
  have hIn : Tendsto u.slice atTop (𝓝 f) := by
    have he : g.val = f :=
      ContinuousMap.ext fun t ↦ (Native.Gluing.chord_constant_of_zeroHamiltonian A hH g t).trans hg
    rw [← he]
    exact u.tendsto_slice_atInput
  have hOut : Tendsto u.slice atBot (𝓝 f) := by
    have he : h.val = f :=
      ContinuousMap.ext fun t ↦ (Native.Gluing.chord_constant_of_zeroHamiltonian A hH h t).trans hh
    rw [← he]
    exact u.tendsto_slice_atOutput
  have hValue (s : ℝ) (hs : dist (u.slice s) f < δ) (t : ℝ) (ht : t ∈ T) :
      ‖ψ (stripMap u.map (s, t))‖ < ε := by
    let t' : ChordInterval := ⟨t, ht⟩
    have htt : chordParameter t = t' := projIcc_of_mem zero_le_one ht
    have hEq : stripMap u.map (s, t) = u.slice s t' := by
      change u.map (stripParameter s, chordParameter t) = _
      rw [htt]
      rfl
    rw [hEq]
    exact mem_ball_zero_iff.1 (hnear
      ((ContinuousMap.dist_apply_le_dist t').trans_lt hs : dist (u.slice s t') (f t') < δ))
  exact ⟨(Metric.tendsto_nhds.1 hOut δ hδ).mono hValue,
    (Metric.tendsto_nhds.1 hIn δ hδ).mono hValue⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Transversality of the two labels gives a discrete intersection. -/
theorem isDiscrete_inter_of_transverse_confined (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap)) :
    IsDiscrete (L₀ ∩ L₁) := by
  subst hL₀ hL₁
  exact isDiscrete_range_inter_of_transverse_embeddings hj₀.isSmoothEmbedding hj₁.isSmoothEmbedding hT

/-- **Confined stationarity of strips with uniformly small windows.** Copy of
`eventually_hamiltonianStrip_stationary_of_all_windows_small` for zero-Hamiltonian strips with values in a compact
set `K` of a target which need not be compact, with closed transverse labels: a bounded-energy sequence whose local
window masses vanish uniformly across the whole strip is eventually stationary. -/
theorem eventually_stationary_of_all_windows_small_confined
    (P : Floer.StripData form) {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap))
    {K : Set M} (hK : IsCompact K)
    {input output : Floer.HamiltonianChord P L₀ L₁} (u : ℕ → Floer.Strip P input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (huK : ∀ n, range (u n).map ⊆ K)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε) :
    ∀ᶠ n in atTop, ¬(u n).Nonstationary := by
  let w (n : ℕ) := stripMap (u n).map
  have hMass' : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ (univ : Set ℝ),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε := by
    intro ε hε
    filter_upwards [hMass ε hε] with n hn s _
    exact hn s
  obtain ⟨hwidth, B, hgrad⟩ := nativeStrip_locallySmallNeck_controls_confined he he' hω hj₀ hj₁
    hL₀ hL₁ hC₀ hC₁ hK u hH huK hA hMass'
  have hUK (n : ℕ) (x : ChordInterval × ChordInterval) : (u n).map x ∈ K := huK n ⟨x, rfl⟩
  have hconst (c : Floer.HamiltonianChord P L₀ L₁) :
      c.val = ContinuousMap.const ChordInterval (c.val chordStart) :=
    ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian P hH c t
  have hpK : output.val chordStart ∈ K := by
    rw [← (u 0).atOutput chordStart]
    exact hUK 0 _
  have hp : output.val chordStart ∈ L₁ := by
    rw [← Native.Gluing.chord_constant_of_zeroHamiltonian P hH output chordFinish]
    exact output.property.2.1
  let p : ↥((L₀ ∩ K) ∩ L₁) := ⟨output.val chordStart, ⟨output.property.1, hpK⟩, hp⟩
  let U (n : ℕ) : C(ℝ × ChordInterval, M) :=
    (⟨(u n).slice, (u n).continuous_slice⟩ : C(ℝ, C(ChordInterval, M))).uncurry
  have hValue (n : ℕ) (s : ℝ) (t : ChordInterval) :
      U n (s, t) = w n (s, t) := by
    change (u n).map (stripParameter s, t) = (u n).map (stripParameter s, chordParameter t)
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    rw [ht]
  have hTime (n : ℕ) (s : ℝ) (t : ChordInterval) :
      w n (s, t) = (u n).complexMap ((s : ℂ) + (t : ℝ) • Complex.I) := by
    rw [← equivRealProdCLM_symm_eq_stripPoint]
    change w n (s, t) = w n (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm (s, (t : ℝ))))
    rw [Complex.equivRealProdCLM.apply_symm_apply]
  have hOut (n : ℕ) : Tendsto (fun s : ℝ ↦ (U n).curry s) atBot
      (𝓝 (ContinuousMap.const ChordInterval (p : M))) := by
    have hm : (fun s : ℝ ↦ (U n).curry s) = (u n).slice := by
      funext s
      exact ContinuousMap.ext fun _ ↦ rfl
    rw [hm]
    change Tendsto (u n).slice atBot
      (𝓝 (ContinuousMap.const ChordInterval (output.val chordStart)))
    rw [← hconst output]
    exact (u n).tendsto_slice_atOutput
  have hCompact₀ : IsCompact (L₀ ∩ K) := hK.inter_left hC₀
  have hdisc : IsDiscrete ((L₀ ∩ K) ∩ L₁) :=
    (isDiscrete_inter_of_transverse_confined hω hj₀ hj₁ hL₀ hL₁ hT).mono
      fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have hNear := whole_strip_tendsto_of_slice_width_atOutput hCompact₀ hC₁ hdisc p U
    (fun n s ↦ ⟨⟨(u n).atLower (stripParameter s), hUK n (stripParameter s, 0)⟩,
      (u n).atUpper (stripParameter s)⟩)
    hOut (fun d hd ↦ by
      filter_upwards [hwidth d hd] with n hn s t
      rw [hValue n s t, hValue n s 0, hTime n s t, hTime n s 0]
      simpa using hn s (mem_univ _) (t : ℝ) t.property)
  have hSame : input.val chordStart = (p : M) := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨n, hn⟩ := (hNear ε hε).exists
    have hIn : Tendsto (fun s : ℝ ↦ (u n).slice s (0 : ChordInterval)) atTop
        (𝓝 (input.val (0 : ChordInterval))) :=
      (continuous_eval_const (0 : ChordInterval)).continuousAt.tendsto.comp
        (u n).tendsto_slice_atInput
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian P hH input] at hIn
    have hlim : Tendsto (fun s : ℝ ↦ U n (s, (0 : ChordInterval))) atTop
        (𝓝 (input.val chordStart)) := hIn
    exact le_of_tendsto (hlim.dist tendsto_const_nhds)
      (Eventually.of_forall fun s ↦ (hn s 0).le)
  obtain ⟨a₀, ha₀⟩ : (p : M) ∈ range j₀ := hL₀ ▸ output.property.1
  obtain ⟨b₀, hb₀⟩ : (p : M) ∈ range j₁ := hL₁ ▸ hp
  let J := P.complexStructure.freezeSmooth 0
  have hJapply (x : M) (v : TangentSpace I x) :
      J.toEndomorphism x v = P.complexStructure.tangentEndomorphism (0, x) v := by
    change (P.complexStructure.freezeSmooth 0).toEndomorphism x v = _
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
    exact P.complexStructure.freeze_apply 0 x v
  have hJ : form.Compatible J := by
    refine ⟨?_, ?_⟩
    · unfold SmoothTwoForm.Invariant
      intro x v w
      simpa only [hJapply] using P.invariant 0 x v w
    · unfold SmoothTwoForm.Tames
      intro x v hv
      simpa only [hJapply] using P.tame 0 x v hv
  have hab₀ : j₀ a₀ = j₁ b₀ := ha₀.trans hb₀.symm
  obtain ⟨ψ, Q, hpψ, hpzero, _, hQ₀, hQ₁, hψ₀, hψ₁, hForm, -⟩ :=
    exists_stripEndDarbouxChart hω hJ hj₀ hj₁ hab₀ (hT a₀ b₀ hab₀)
  rw [ha₀] at hpψ hpzero
  rw [← hL₀] at hψ₀
  rw [← hL₁] at hψ₁
  obtain ⟨R, hR, hRψ⟩ := Metric.isOpen_iff.1 ψ.open_source (p : M) hpψ
  let Kc := closedBall (p : M) (R / 2) ∩ K
  have hKc : IsCompact Kc := hK.inter_left isClosed_closedBall
  have hKψ : Kc ⊆ ψ.source :=
    fun _ hx ↦ ((closedBall_subset_ball (half_lt_self hR)).trans hRψ) hx.1
  obtain ⟨C, hC, hChart⟩ := exists_nativeStrip_chart_gradientBound
    he.isEmbedding he' ψ hKc hKψ (D := P)
  have hMap : ∀ᶠ n in atTop, MapsTo (w n) closedStrip Kc := by
    filter_upwards [hNear (R / 2) (half_pos hR)] with n hn z hz
    exact ⟨ball_subset_closedBall (show w n z ∈ ball (p : M) (R / 2) from
      (hValue n z.1 ⟨z.2, hz⟩) ▸ (hn z.1 ⟨z.2, hz⟩)),
      hUK n (stripParameter z.1, chordParameter z.2)⟩
  filter_upwards [hMap, hgrad] with n hn hGn hNonstationary
  have hZero : (u n).energy = 0 := by
    refine strip_energy_eq_zero_of_bounded_cut_confined hH ψ hForm hQ₀ hQ₁ hψ₀ hψ₁
      (u n) (hn.mono_right hKψ)
      (chart_values_shrink_confined hH (u n) ψ (p : M) hpψ hpzero hSame rfl)
      (B := C * max B 0) (mul_nonneg hC.le (le_max_right _ _)) ?_
    intro a b hab s hs t ht
    have hs' : s ∈ Icc a b := by
      rcases Set.mem_insert_iff.1 hs with rfl | heq
      · exact left_mem_Icc.2 hab.le
      rw [mem_singleton_iff.1 heq]
      exact right_mem_Icc.2 hab.le
    have hz : (s, t) ∈ Icc a b ×ˢ T := ⟨hs', ht⟩
    have hOp := hChart (u n) hab (hn.mono_left (fun _ h ↦ h.2)) (s, t) hz
    have hG := hGn (Complex.equivRealProdCLM.symm (s, t)) ht (mem_univ _)
    have hD : ‖fderivWithin ℝ (ψ ∘ w n) (Icc a b ×ˢ T) (s, t)‖ ≤ C * max B 0 :=
      hOp.trans (mul_le_mul_of_nonneg_left (hG.trans (le_max_left _ _)) hC.le)
    exact (ContinuousLinearMap.le_opNorm _ (0, 1)).trans (by
      simpa only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] using hD)
  exact ((u n).energy_pos_of_nonstationary_hamiltonian hNonstationary).ne' hZero

/-- **Confined analytic gap at fixed chords.** Copy of `exists_hamiltonianStrip_analytic_energyGap_at_chords`:
for any two chords, nonstationary zero-Hamiltonian strips with values in `K` between them have energy bounded below
by a positive constant. -/
theorem exists_confined_analytic_energyGap_at_chords
    (P : Floer.StripData form) {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap))
    {K : Set M} (hK : IsCompact K)
    (input output : Floer.HamiltonianChord P L₀ L₁) :
    ∃ η > (0 : ℝ), ∀ u : Floer.Strip P input output,
      range u.map ⊆ K → u.Nonstationary → η ≤ u.energy := by
  classical
  by_contra! h
  have hinv (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose u huK hu hE using fun n : ℕ ↦ h _ (hinv n)
  have hBound (n : ℕ) : (u n).energy ≤ 1 := by
    have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact (hE n).le.trans ((div_le_one (by positivity)).2 hN)
  have hZero : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (u n).energy_nonneg) (fun n ↦ (hE n).le)
      (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hMass (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ s : ℝ,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε := by
    filter_upwards [hZero.eventually (gt_mem_nhds hε)] with n hn s
    have hm := setIntegral_le_integral (u n).integrable_complexDensity
      (Eventually.of_forall (u n).complexDensity_nonneg)
      (s := affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2))
    rw [(u n).integral_complexDensity] at hm
    exact hm.trans_lt hn
  obtain ⟨n, hn⟩ := (eventually_stationary_of_all_windows_small_confined
    P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hT hK u hBound huK hMass).exists
  exact hn (hu n)

/-- **Confined analytic energy gap.** Copy of `exists_hamiltonianStrip_analytic_energyGap` for zero-Hamiltonian
strips with values in a compact set `K` of a target which need not be compact, with closed transverse labels: one
positive lower bound for the energy of every nonstationary strip with values in `K`, between any two chords.
The chords of such strips start at points of the compact discrete set `L₀ ∩ L₁ ∩ K`, so only finitely many pairs of
chords occur; no finiteness of the set of all chords is used. -/
theorem exists_confined_analytic_energyGap
    (P : Floer.StripData form) (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap))
    {K : Set M} (hK : IsCompact K) :
    ∃ η > (0 : ℝ), ∀ (input output : Floer.HamiltonianChord P L₀ L₁)
      (u : Floer.Strip P input output), range u.map ⊆ K → u.Nonstationary → η ≤ u.energy := by
  classical
  let C := {c : Floer.HamiltonianChord P L₀ L₁ // c.val chordStart ∈ K}
  have hdisc : IsDiscrete ((L₀ ∩ L₁) ∩ K) :=
    (isDiscrete_inter_of_transverse_confined hω hj₀ hj₁ hL₀ hL₁ hT).mono inter_subset_left
  have hfin : ((L₀ ∩ L₁) ∩ K).Finite := (hK.inter_left (hC₀.inter hC₁)).finite hdisc
  have hend (c : Floer.HamiltonianChord P L₀ L₁) : c.val chordStart ∈ L₁ := by
    rw [← Native.Gluing.chord_constant_of_zeroHamiltonian P hH c chordFinish]
    exact c.property.2.1
  let ι : C → ↥((L₀ ∩ L₁) ∩ K) := fun c ↦ ⟨c.1.val chordStart, ⟨c.1.property.1, hend c.1⟩, c.2⟩
  have hι : Injective ι := fun c c' hcc' ↦
    Subtype.ext (chord_eq_of_start_eq_confined hH (congrArg Subtype.val hcc'))
  have : Finite ↥((L₀ ∩ L₁) ∩ K) := hfin.to_subtype
  have : Finite C := Finite.of_injective ι hι
  let R := C × C
  have hBounds (x : R) := exists_confined_analytic_energyGap_at_chords
    P he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hT hK x.1.1 x.2.1
  choose d hd hGap using hBounds
  have hNear : ∀ᶠ z : ℝ in 𝓝 0, ∀ x : R, z < d x :=
    eventually_all.2 fun x ↦ gt_mem_nhds (hd x)
  obtain ⟨r, hr, hAll⟩ := Metric.mem_nhds_iff.1 hNear
  refine ⟨r / 2, half_pos hr, fun input output u huK hu ↦ ?_⟩
  have hinK : input.val chordStart ∈ K := by
    rw [← u.atInput chordStart]
    exact huK ⟨_, rfl⟩
  have houtK : output.val chordStart ∈ K := by
    rw [← u.atOutput chordStart]
    exact huK ⟨_, rfl⟩
  have hm : r / 2 ∈ ball (0 : ℝ) r := by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact (hAll hm (⟨input, hinK⟩, ⟨output, houtK⟩)).le.trans
    (hGap (⟨input, hinK⟩, ⟨output, houtK⟩) u huK hu)

end Gap

end JainFirst.Unconditional.CrossBlock.Confined
