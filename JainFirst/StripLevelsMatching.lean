module

public import JainFirst.StripLevelsConfinement
public import JainFirst.StripLevelsOrder
public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessEnergy
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Translation limits and matching Hamiltonian chords

Finite differences of translation parameters give the same limiting strip up to
translation. Native compactifications give uniform limits to the actual time-dependent
chords. Whole-neck small oscillation then identifies adjacent chord limits as complete
chord maps, including both endpoints.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {X M : Type*} [TopologicalSpace X] [MetricSpace M]

/-- Locally uniform convergence permits evaluation at moving source points, including
points on a closed boundary. Continuity is required only for the limiting map there. -/
theorem tendsto_evaluation_of_locallyUniformlyOn {f : ℕ → X → M} {g : X → M}
    {S : Set X} {z : ℕ → X} {x : X}
    (hf : TendstoLocallyUniformlyOn f g atTop S) (hx : x ∈ S)
    (hg : ContinuousWithinAt g S x) (hz : Tendsto z atTop (𝓝[S] x)) :
    Tendsto (fun n ↦ f n (z n)) atTop (𝓝 (g x)) := by
  have hnear := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hf) x hx
  have heval := hnear.comp (tendsto_id.prodMk hz)
  exact (hg.tendsto.comp hz).congr_uniformity heval

/-- Limits extracted at translations with a finite relative offset differ by precisely
that translation. This prevents counting two finite-offset normalizations as two levels. -/
theorem translated_limits_eq_of_tendsto_difference
    {u : ℕ → ℝ × ℝ → M} {left right : ℕ → ℝ} {g₀ g₁ : ℝ × ℝ → M} {d : ℝ}
    (hleft : TendstoLocallyUniformlyOn
      (fun n z ↦ u n (left n + z.1, z.2)) g₀ atTop (univ ×ˢ Icc (0 : ℝ) 1))
    (hright : TendstoLocallyUniformlyOn
      (fun n z ↦ u n (right n + z.1, z.2)) g₁ atTop (univ ×ˢ Icc (0 : ℝ) 1))
    (hg₀ : ContinuousOn g₀ (univ ×ˢ Icc (0 : ℝ) 1))
    (hd : Tendsto (fun n ↦ right n - left n) atTop (𝓝 d)) :
    ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, g₁ z = g₀ (d + z.1, z.2) := by
  intro z hz
  have hz' : (d + z.1, z.2) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, hz.2⟩
  have hmove : Tendsto (fun n ↦ (right n - left n + z.1, z.2))
      atTop (𝓝[univ ×ˢ Icc (0 : ℝ) 1] (d + z.1, z.2)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hd.add_const z.1).prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun _ ↦ ⟨mem_univ _, hz.2⟩⟩
  have h := tendsto_evaluation_of_locallyUniformlyOn hleft hz' (hg₀ _ hz') hmove
  have heq (n : ℕ) : left n + (right n - left n + z.1) = right n + z.1 := by ring
  simp only [heq] at h
  exact tendsto_nhds_unique (hright.tendsto_at hz) h

/-- Two limiting chord maps coincide when the distance between the intervening slices
tends to zero. Equality holds at all times, including the two Lagrangian endpoints. -/
theorem chord_eq_of_neck_oscillation {T : Type*} [TopologicalSpace T]
    {u v : ℕ → T → M} {x y : C(T, M)}
    (hleft : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t)))
    (hright : ∀ t, Tendsto (fun n ↦ v n t) atTop (𝓝 (y t)))
    (hosc : ∀ t, Tendsto (fun n ↦ dist (u n t) (v n t)) atTop (𝓝 0)) : x = y := by
  ext t
  exact tendsto_nhds_unique ((hleft t).congr_dist (hosc t)) (hright t)

/-- Whole-neck confinement at radii tending to zero proves uniform vanishing of
oscillation over all slice pairs and all times, with no restriction on neck length. -/
theorem whole_neck_oscillation_tendsto_zero {T : Type*} [TopologicalSpace T]
    [CompactSpace T] {C : Type*} {w : ℕ → ℝ → C(T, M)} {x : C → C(T, M)} {c₀ : C}
    {a b ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (hw : ∀ n, ContinuousOn (w n) (Icc (a n) (b n)))
    (hsep : ∀ n c, c ≠ c₀ → 3 * ε n ≤ dist (x c₀) (x c))
    (hstart : ∀ n t, dist (w n (a n) t) (x c₀ t) < ε n)
    (hnear : ∀ n s, s ∈ Icc (a n) (b n) → ∃ c, ∀ t,
      dist (w n s t) (x c t) < ε n) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      ∀ r ∈ Icc (a n) (b n), ∀ t, dist (w n s t) (w n r t) < η := by
  intro η hη
  have hsmall : ∀ᶠ n in atTop, ε n < η / 2 :=
    hεlim.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hsmall] with n hn
  have hconf := whole_neck_near_one_chord (x := x) (c₀ := c₀)
    (hε n) (hw n) (hsep n) (hstart n) (hnear n)
  intro s hs r hr t
  have htri := dist_triangle (w n s t) (x c₀ t) (w n r t)
  rw [dist_comm (x c₀ t) (w n r t)] at htri
  linarith [hconf s hs t, hconf r hr t]

end JainFirst.StripCompactness

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- An actual native strip slice as a continuous map of the full chord interval. -/
@[expose]
def Strip.slice (u : Strip D input output) (s : ℝ) : C(ChordInterval, M) :=
  u.map.curry (stripParameter s)

/-- Evaluation of a native slice is evaluation of its compactified strip map. -/
@[simp]
theorem Strip.slice_apply (u : Strip D input output) (s : ℝ) (t : ChordInterval) :
    u.slice s t = u.map (stripParameter s, t) := rfl

/-- Native strip slices form a continuous path in the uniform metric. -/
theorem Strip.continuous_slice (u : Strip D input output) : Continuous u.slice := by
  have hparam : Continuous stripParameter := by
    apply Continuous.subtype_mk
    change Continuous (fun s : ℝ ↦ (1 + s / Real.sqrt (1 + s ^ 2)) / 2)
    exact (continuous_const.add (continuous_id.div
      (continuous_const.add (continuous_id.pow 2)).sqrt
      (fun s ↦ ne_of_gt (Real.sqrt_pos.2
        (show 0 < 1 + s ^ 2 by linarith [sq_nonneg s]))))).div_const 2
  exact u.map.curry.continuous.comp hparam

/-- The actual native strip slices converge uniformly to its prescribed input chord.
The Hamiltonian and almost complex structure may depend on time. -/
theorem Strip.tendsto_slice_atInput (u : Strip D input output) :
    Tendsto u.slice atTop (𝓝 input.val) := by
  unfold Strip.slice
  have h := u.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop
  have heq : u.map.curry chordFinish = input.val := by ext t; exact u.atInput t
  simpa only [Function.comp_def, heq] using h

/-- The actual native strip slices converge uniformly to its prescribed output chord. -/
theorem Strip.tendsto_slice_atOutput (u : Strip D input output) :
    Tendsto u.slice atBot (𝓝 output.val) := by
  unfold Strip.slice
  have h := u.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot
  have heq : u.map.curry chordStart = output.val := by ext t; exact u.atOutput t
  simpa only [Function.comp_def, heq] using h

/-- Matching at a broken end identifies actual Hamiltonian chords as chords, rather
than only identifying one point on their images. -/
theorem hamiltonianChord_eq_of_neck_oscillation
    {x y : HamiltonianChord D L₀ L₁} {u v : ℕ → ChordInterval → M}
    (hleft : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (x.val t)))
    (hright : ∀ t, Tendsto (fun n ↦ v n t) atTop (𝓝 (y.val t)))
    (hosc : ∀ t, Tendsto (fun n ↦ dist (u n t) (v n t)) atTop (𝓝 0)) : x = y :=
  Subtype.ext (StripCompactness.chord_eq_of_neck_oscillation hleft hright hosc)

/-- A native Floer neck stays in a chart once all its slices are close to separated
actual chords and the first slice is close to the selected chord. Continuity of the
slice path is discharged from the native compactification. -/
theorem Strip.whole_neck_mapsTo_chart (u : Strip D input output)
    {C : Type*} {x : C → HamiltonianChord D L₀ L₁} {c₀ : C}
    {a b ε : ℝ} {U : Set M} (hε : 0 < ε)
    (hsep : ∀ c, c ≠ c₀ → 3 * ε ≤ dist (x c₀).val (x c).val)
    (hstart : ∀ t, dist (u.slice a t) ((x c₀).val t) < ε)
    (hnear : ∀ s ∈ Icc a b, ∃ c, ∀ t, dist (u.slice s t) ((x c).val t) < ε)
    (htube : ∀ t, ball ((x c₀).val t) ε ⊆ U) :
    ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, stripMap u.map z ∈ U := by
  have h := StripCompactness.whole_neck_mapsTo_chart (x := fun c ↦ (x c).val) hε
    u.continuous_slice.continuousOn hsep hstart hnear htube
  intro z hz
  exact h z.1 hz.1 (chordParameter z.2)

/-- Prescribed energy fractions give strictly ordered translations for actual
nonstationary Hamiltonian strips, with their geometric energy densities. -/
theorem exists_ordered_hamiltonian_strip_fraction_shifts
    (u : ℕ → Strip D input output) (hu : ∀ n, (u n).Nonstationary)
    {N : ℕ} {θ : Fin N → ℝ} (hθ : StrictMono θ)
    (hθpos : ∀ i, 0 < θ i) (hθone : ∀ i, θ i < 1) :
    ∃ shift : ℕ → Fin N → ℝ, (∀ n, StrictMono (shift n)) ∧ ∀ n i,
      (∫ z in Iic (shift n i) ×ˢ Icc (0 : ℝ) 1, stripDensity D (u n).map z) =
        θ i * (u n).energy := by
  let f (n : ℕ) (s : ℝ) := ∫ t in Icc (0 : ℝ) 1, stripDensity D (u n).map (s, t)
  have hi (n : ℕ) : Integrable (stripDensity D (u n).map)
      (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have h := (u n).finiteEnergy
    rw [IntegrableOn, restrict_openStrip_eq_closedStrip] at h
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      using h
  have hf (n : ℕ) : Integrable (f n) := (hi n).integral_prod_left
  have htotal (n : ℕ) : (∫ s, f n s) = (u n).energy := by
    rw [Strip.energy, restrict_openStrip_eq_closedStrip]
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      using (integral_prod (stripDensity D (u n).map) (hi n)).symm
  have hpos (n : ℕ) : ∀ᵐ s, 0 ≤ f n s := by
    apply Eventually.of_forall
    intro s
    dsimp only [f]
    rw [integral_Icc_eq_integral_Ioo]
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun t ht ↦ (u n).density_nonneg ht))
  obtain ⟨shift, hshift, hcut⟩ := StripCompactness.exists_ordered_fraction_shifts hf hpos
    (fun n ↦ by rw [htotal]; exact (u n).energy_pos_of_nonstationary_hamiltonian (hu n))
    hθ hθpos hθone
  refine ⟨shift, hshift, fun n i ↦ ?_⟩
  have hrect : IntegrableOn (stripDensity D (u n).map)
      (Iic (shift n i) ×ˢ Icc (0 : ℝ) 1) := by
    have hbase : IntegrableOn (stripDensity D (u n).map) (univ ×ˢ Icc (0 : ℝ) 1) := by
      rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
      exact (u n).finiteEnergy
    exact hbase.mono_set (prod_mono (subset_univ _) Subset.rfl)
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by
    rwa [← Measure.volume_eq_prod] : IntegrableOn (stripDensity D (u n).map)
      (Iic (shift n i) ×ˢ Icc (0 : ℝ) 1) (volume.prod volume))]
  exact (hcut n i).trans (by rw [htotal])

end JainFirst.Floer
