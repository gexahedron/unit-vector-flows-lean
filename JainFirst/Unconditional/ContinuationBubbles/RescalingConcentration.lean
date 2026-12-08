module

public import JainFirst.Floer.ContinuationEnergy
public import JainFirst.Unconditional.CrossBlock.Compactness.DensityBound
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.MeasureTheory.Integral.EnergyConcentration

/-!
# Actual embedded gradients at continuation energy concentrations

On every compact source window a smooth, domain-dependent Hamiltonian has
uniformly bounded embedded vector fields. The actual continuation density is
therefore controlled by the original embedded gradient, with a linear
Hamiltonian error. Positive native concentration forces gradients to blow up
at actual source points, without a change of frame or a selected limiting map.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "S" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- In a specified compact source window, the actual continuation Hamiltonian
does not allow concentration without intrinsic derivative blow-up. -/
theorem exists_confined_continuationDensity_le_embeddedGradient_on_compact
    (hω : form.IsNondegenerate) {e : M → V}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, V) ∞ e)
    {A : Set (ℝ × ℝ)} (hA : IsCompact A) {K : Set M} (hK : IsCompact K) :
    ∃ C > 0, ∃ B ≥ 0, ∀ (u : ContinuationStrip D lower upper input output), ∀ z ∈ A ∩ openStrip,
      stripMap u.map z ∈ K →
      let a := ‖fderivWithin ℝ (e ∘ stripMap u.map) closedStrip z‖
      continuationDensity D u.map z ≤ C * (a * (a + B)) := by
  obtain ⟨C, hC, hform⟩ :=
    CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined form he he' hK
  let X (z : ℝ × ℝ) (x : M) := form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z, y)) x
  have hHam : ContMDiff ((S).prod I) 𝓘(ℝ) ((0 : WithTop ℕ∞) + 1)
      (uncurry (fun z x ↦ D.hamiltonian (z, x))) := D.hamiltonian.contMDiff.of_le (by simp)
  have hX : Continuous (fun p : (ℝ × ℝ) × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (J := S) (n := 0) (by simp) hHam).continuous
  have hE := (he'.contMDiff.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hX
  obtain ⟨B, hB⟩ := (hA.prod hK).exists_bound_of_continuousOn hE.continuousOn
  refine ⟨C, hC, max B 0, le_max_right _ _, ?_⟩
  intro u z hz hx
  let L := fderivWithin ℝ (e ∘ stripMap u.map) closedStrip z
  let x := stripMap u.map z
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hzN : closedStrip ∈ 𝓝 z := mem_of_superset (hOpen.mem_nhds hz.2)
    (fun p hp ↦ Ioo_subset_Icc_self hp)
  have hm := ((u.smooth.mono (fun _ hp ↦ Ioo_subset_Icc_self hp)).contMDiffAt
    (hOpen.mem_nhds hz.2)).mdifferentiableAt (by simp)
  have hchain (a : ℝ × ℝ) :
      mvfderiv I e x (mfderiv S I (stripMap u.map) z a) = L a := by
    change _ = fderivWithin ℝ (e ∘ stripMap u.map) closedStrip z a
    rw [fderivWithin_of_mem_nhds hzN, ← mvfderiv_eq_fderiv_apply,
      mvfderiv_comp_apply z (he'.contMDiff.mdifferentiable (by simp) _) hm]
  have hds : ‖L (1, 0)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (by simp)
  have hdt : ‖L (0, 1)‖ ≤ ‖L‖ :=
    (L.le_opNorm _).trans (by simp)
  change form.eval₂ x (mfderiv S I (stripMap u.map) z (1, 0))
    (mfderiv S I (stripMap u.map) z (0, 1) - X z x) ≤ C * (‖L‖ * (‖L‖ + max B 0))
  apply (le_abs_self _).trans
  refine (hform x hx _ _).trans ?_
  rw [map_sub, hchain (1, 0), hchain (0, 1)]
  have hXbound : ‖mvfderiv I e x (X z x)‖ ≤ max B 0 :=
    (hB (z, x) ⟨hz.1, hx⟩).trans (le_max_left _ _)
  have hd : ‖L (0, 1) - mvfderiv I e x (X z x)‖ ≤ ‖L‖ + max B 0 :=
    (norm_sub_le _ _).trans (add_le_add hdt hXbound)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hds hd (norm_nonneg _) (norm_nonneg _)) hC.le

/-- An actual positive energy concentration of genuine continuation strips
picks out an original subsequence and original points where the embedded
gradients diverge. The points can lie arbitrarily near either boundary. -/
theorem exists_confined_continuation_blowup_centers_of_concentrated_mass
    (hω : form.IsNondegenerate) {e : M → V}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, V) ∞ e)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {z₀ : ℝ × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hmass : ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ openStrip, continuationDensity D (u n).map z) :
    ∃ (φ : ℕ → ℕ) (z : ℕ → ℝ × ℝ), StrictMono φ ∧ (∀ n, z n ∈ openStrip) ∧
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto (fun n ↦
        ‖fderivWithin ℝ (e ∘ stripMap (u (φ n)).map) closedStrip (z n)‖) atTop atTop := by
  let Ω := closedBall z₀ 1 ∩ openStrip
  obtain ⟨C, hC, B, hB, hbd⟩ := exists_confined_continuationDensity_le_embeddedGradient_on_compact
    hω he he' (isCompact_closedBall z₀ 1) hK (D := D) (lower := lower) (upper := upper)
    (input := input) (output := output)
  have hge (A : ℝ) : ∃ A', ∀ n, ∀ z ∈ Ω,
      ‖fderivWithin ℝ (e ∘ stripMap (u n).map) closedStrip z‖ ≤ A →
      continuationDensity D (u n).map z ≤ A' := by
    refine ⟨C * (max A 0 * (max A 0 + B)), fun n z hz ha ↦ (hbd (u n) z hz (hConf n (Ioo_subset_Icc_self hz.2))).trans ?_⟩
    have hh := ha.trans (le_max_left A (0 : ℝ))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hh (add_le_add hh (le_refl B)) (by positivity) (le_max_right _ _)) hC.le
  have hconc (r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ Ω, continuationDensity D (u n).map z := by
    filter_upwards [hmass (min r 1) (lt_min hr one_pos)] with n hn
    refine hn.trans (setIntegral_mono_set
      ((u n).finiteEnergy.mono_set (fun _ hz ↦ hz.2.2)) ?_ ?_)
    · exact ae_restrict_of_forall_mem ((isOpen_ball.measurableSet.inter
        (isClosed_closedBall.measurableSet.inter (isOpen_Ioo.preimage continuous_snd).measurableSet)))
        (fun _ hz ↦ (u n).density_nonneg hz.2.2)
    · exact Eventually.of_forall fun z hz ↦
        ⟨ball_subset_ball (min_le_left _ _) hz.1,
          ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hz.1), hz.2⟩
  have hzero : (volume : Measure (ℝ × ℝ)) {z₀} = 0 := by
    have heq : ({z₀} : Set (ℝ × ℝ)) = {z₀.1} ×ˢ {z₀.2} := by
      ext z
      simp [Prod.ext_iff]
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  obtain ⟨φ, hφ, z, hz, hlim, hblow⟩ :=
    exists_strictMono_tendsto_atTop_of_forall_eventually_le_setIntegral_ball
      (g := fun n z ↦ ‖fderivWithin ℝ (e ∘ stripMap (u n).map) closedStrip z‖)
      hδ hzero ⟨1, one_pos, (measure_ball_lt_top).ne⟩ hge hconc
  exact ⟨φ, z, hφ, fun n ↦ (hz n).2, hlim, hblow⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_confined_continuationDensity_le_embeddedGradient_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_confined_continuationDensity_le_embeddedGradient_on_compact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_confined_continuation_blowup_centers_of_concentrated_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_confined_continuation_blowup_centers_of_concentrated_mass
