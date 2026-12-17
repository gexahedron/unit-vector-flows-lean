module

public import JainFirst.Pairwise.StripChartSliceEnergy
public import JainFirst.Pairwise.StripEndSmallCaps
public import JainFirst.Floer.ContinuationEnergy
import all JainFirst.Pairwise.StripEnergySlices
import all JainFirst.Floer.ContinuationCore
import all JainFirst.StripCapsChart

/-!
# Vanishing caps for cylindrical continuation data

Finite continuation energy supplies exhausting cuts with bounded slice energy.
At a cylindrical end, the ordinary end data give uniform chart estimates for
the actual continuation equation. Together with continuous compactification,
these estimates make the areas of the actual radial caps tend to zero.
No cap-area bound, convergence rate, or labelled-class identity is an input.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "T" => Icc (0 : ℝ) 1
local notation "Tᵒ" => Ioo (0 : ℝ) 1
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Literal agreement of the Hamiltonian and the almost-complex structure
with ordinary strip data along a longitudinal slice. -/
def ContinuationData.AgreesOnSlice (D : ContinuationData form)
    (D₀ : StripData form) (s : ℝ) : Prop :=
  (∀ t x, D.hamiltonian ((s, t), x) = D₀.hamiltonian (t, x)) ∧
  (∀ t x, D.complexStructure.tangentEndomorphism ((s, t), x) =
    D₀.complexStructure.tangentEndomorphism (t, x))

/-- The actual density is the tame square of the longitudinal derivative. -/
theorem ContinuationStrip.density_eq_tame_square
    (u : ContinuationStrip D lower upper input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    continuationDensity D u.map z = form.eval₂ (stripMap u.map z)
      (mfderiv IR I (stripMap u.map) z (1, 0))
      (D.complexStructure.tangentEndomorphism (z, stripMap u.map z)
        (mfderiv IR I (stripMap u.map) z (1, 0))) := by
  rw [continuationDensity, u.timeDerivative_eq_complexStructure hz]

/-- The integral of the actual Floer density over one closed vertical slice. -/
def ContinuationStrip.sliceEnergy (u : ContinuationStrip D lower upper input output) (s : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, continuationDensity D u.map (s, t)

/-- Slice energy is nonnegative, regardless of integrability at the chosen slice. -/
theorem ContinuationStrip.sliceEnergy_nonneg (u : ContinuationStrip D lower upper input output) (s : ℝ) :
    0 ≤ u.sliceEnergy s := by
  rw [ContinuationStrip.sliceEnergy, integral_Icc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo (fun t ht ↦ u.density_nonneg ht)

/-- Finite strip energy implies integrability of the actual slice-energy function. -/
theorem ContinuationStrip.integrable_sliceEnergy (u : ContinuationStrip D lower upper input output) :
    Integrable u.sliceEnergy := by
  have hi : IntegrableOn (continuationDensity D u.map)
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hi
  exact hi.integral_prod_left

/-- Almost every vertical slice has an integrable actual Floer density. -/
theorem ContinuationStrip.ae_integrable_density_slice (u : ContinuationStrip D lower upper input output) :
    ∀ᵐ s, IntegrableOn (fun t ↦ continuationDensity D u.map (s, t)) (Icc (0 : ℝ) 1) := by
  have hi : IntegrableOn (continuationDensity D u.map)
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hi
  exact hi.prod_right_ae

/-- Actual Hamiltonian strips admit exhausting cuts whose slices are integrable
and whose slice energies satisfy any prescribed positive bound. -/
theorem ContinuationStrip.exists_energy_controlled_cuts (u : ContinuationStrip D lower upper input output)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      ∀ n, a n ≤ -(n : ℝ) ∧ (n : ℝ) ≤ b n ∧
        IntegrableOn (fun t ↦ continuationDensity D u.map (a n, t)) (Icc (0 : ℝ) 1) ∧
        IntegrableOn (fun t ↦ continuationDensity D u.map (b n, t)) (Icc (0 : ℝ) 1) ∧
        u.sliceEnergy (a n) ≤ ε ∧ u.sliceEnergy (b n) ≤ ε :=
  exists_exhausting_cuts_of_integrable_ae u.integrable_sliceEnergy
    u.ae_integrable_density_slice hε

/-- The pointwise vertical estimate needs the target map to be smooth only
near the actual strip point. In particular it applies to a partial chart. -/
theorem ContinuationStrip.vertical_deriv_sq_le_of_contMDiffAt (u : ContinuationStrip D lower upper input output) {ι : M → V}
    {A B : ℝ} {z : ℝ × ℝ}
    (hι : ContMDiffAt I 𝓘(ℝ, V) 1 ι (stripMap u.map z))
    (hz : z ∈ openStrip)
    (hA : ∀ v : TangentSpace I (stripMap u.map z),
      ‖mvfderiv I ι (stripMap u.map z)
        (D.complexStructure.tangentEndomorphism (z, stripMap u.map z) v)‖ ^ 2 ≤
      A * form.eval₂ (stripMap u.map z) v
        (D.complexStructure.tangentEndomorphism (z, stripMap u.map z) v))
    (hB : ‖mvfderiv I ι (stripMap u.map z)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z, x)) (stripMap u.map z))‖ ≤ B) :
    ‖deriv (fun t ↦ ι (stripMap u.map (z.1, t))) z.2‖ ^ 2 ≤
      2 * A * continuationDensity D u.map z + 2 * B ^ 2 := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z :=
    ((u.smooth.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := hι.mdifferentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (ι ∘ stripMap u.map) z :=
    mdifferentiableAt_iff_differentiableAt.1 (hi.comp z hu)
  have hv : deriv (fun t ↦ ι (stripMap u.map (z.1, t))) z.2 =
      fderiv ℝ (ι ∘ stripMap u.map) z (0, 1) := by
    have hline : HasDerivAt (fun t : ℝ ↦ (z.1, t)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact (hcomp.hasFDerivAt.comp_hasDerivAt z.2 hline).deriv
  have hchain : fderiv ℝ (ι ∘ stripMap u.map) z (0, 1) =
      mvfderiv I ι (stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1)) :=
    (mvfderiv_eq_fderiv_apply (ι ∘ stripMap u.map) z (0, 1)).symm.trans
      (mvfderiv_comp_apply z hi hu (0, 1))
  have htime : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1) =
      continuationTimeDerivative D u.map z +
        form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z, x)) (stripMap u.map z) := by
    simp only [continuationTimeDerivative, sub_add_cancel]
  rw [hv, hchain, htime, map_add, u.timeDerivative_eq_complexStructure hz]
  have hsq := hA (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))
  rw [← u.density_eq_tame_square hz] at hsq
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hn := norm_add_le
    (mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))))
    (mvfderiv I ι (stripMap u.map z)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z, x)) (stripMap u.map z)))
  have hsquare := sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) hB0) |>.2 (hn.trans (add_le_add le_rfl hB))
  nlinarith [sq_nonneg
    (‖mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0)))‖ - B),
    norm_nonneg (mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))))]


/-- The native pointwise estimate integrates over a genuine closed coordinate
slice. Only integrability of the actual Floer density on that slice is needed. -/
theorem ContinuationStrip.integral_chartSlice_speedSq_le (u : ContinuationStrip D lower upper input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {s A B : ℝ}
    (hψ : ∀ t ∈ T, stripMap u.map (s, t) ∈ ψ.source)
    (hA : ∀ t ∈ Tᵒ, ∀ v : TangentSpace I (stripMap u.map (s, t)),
      ‖mvfderiv I ψ (stripMap u.map (s, t))
        (D.complexStructure.tangentEndomorphism ((s, t), stripMap u.map (s, t)) v)‖ ^ 2 ≤
      A * form.eval₂ (stripMap u.map (s, t)) v
        (D.complexStructure.tangentEndomorphism ((s, t), stripMap u.map (s, t)) v))
    (hB : ∀ t ∈ Tᵒ, ‖mvfderiv I ψ (stripMap u.map (s, t))
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian ((s, t), x))
        (stripMap u.map (s, t)))‖ ≤ B)
    (hE : IntegrableOn (fun t ↦ continuationDensity D u.map (s, t)) T) :
    (∫ t in T, ‖derivWithin (stripCapSlice ψ (stripMap u.map) s) T t‖ ^ 2) ≤
      2 * A * u.sliceEnergy s + 2 * B ^ 2 := by
  have hu : ContMDiffOn IR I 2 (stripMap u.map) ((univ : Set ℝ) ×ˢ T) :=
    (u.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).mono (fun _ hz ↦ hz.2)
  have hv : ContDiffOn ℝ 2 (stripCapSlice ψ (stripMap u.map) s) T :=
    contDiffOn_stripCapSlice (k := 2) (by norm_num) ψ hu hψ
  have hq : IntegrableOn
      (fun t ↦ ‖derivWithin (stripCapSlice ψ (stripMap u.map) s) T t‖ ^ 2) T :=
    ((hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)).norm.pow 2).integrableOn_Icc
  have hdom (t : ℝ) (ht : t ∈ Tᵒ) :
      ‖derivWithin (stripCapSlice ψ (stripMap u.map) s) T t‖ ^ 2 ≤
        2 * A * continuationDensity D u.map (s, t) + 2 * B ^ 2 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    have hψt : ContMDiffAt I 𝓘(ℝ, V) 1 ψ (stripMap u.map (s, t)) :=
      (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds
        (hψ t (Ioo_subset_Icc_self ht)))).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    exact u.vertical_deriv_sq_le_of_contMDiffAt (ι := ψ) (z := (s, t)) hψt ht
      (hA t ht) (hB t ht)
  have hq' := hq.mono_set Ioo_subset_Icc_self
  have hE' := hE.mono_set Ioo_subset_Icc_self
  have hI := setIntegral_mono_on hq'
    ((hE'.const_mul (2 * A)).add (integrableOn_const (by simp))) measurableSet_Ioo hdom
  simp only [Pi.add_apply] at hI
  rw [integral_add (hE'.const_mul (2 * A)) (integrableOn_const (by simp)),
    integral_const_mul] at hI
  simp only [integral_const, Measure.restrict_apply_univ, Measure.real,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul, one_mul] at hI
  simpa only [ContinuationStrip.sliceEnergy, integral_Icc_eq_integral_Ioo] using hI


/-- Continuous compactification gives uniform coordinate smallness at a
constant input chord in every prescribed centred partial chart. -/
theorem ContinuationStrip.eventually_chart_small_atInput (u : ContinuationStrip D lower upper input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M}
    (hx : x ∈ ψ.source) (hcentre : ψ x = 0) (hend : ∀ t, input t = x)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in atTop, ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (s, t))‖ ≤ r := by
  have hn : ψ.source ∩ ψ ⁻¹' ball (0 : V) r ∈ 𝓝 x :=
    inter_mem (ψ.open_source.mem_nhds hx)
      ((ψ.toOpenPartialHomeomorph.continuousAt hx).preimage_mem_nhds
        (isOpen_ball.mem_nhds (by
          change ψ x ∈ ball (0 : V) r
          rw [hcentre]
          exact mem_ball_self hr)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atTop u.map) δ hδ
  filter_upwards [hu] with s hs t _
  have hnear : stripMap u.map (s, t) ∈ ball x δ := by
    simpa only [stripMap, u.atInput, hend, mem_ball, dist_comm] using hs (chordParameter t)
  exact ⟨(hsub hnear).1, (by simpa only [mem_preimage, mem_ball, dist_zero_right]
    using (hsub hnear).2 : ‖ψ (stripMap u.map (s, t))‖ < r).le⟩

/-- The same uniform coordinate smallness holds at the constant output chord. -/
theorem ContinuationStrip.eventually_chart_small_atOutput (u : ContinuationStrip D lower upper input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M}
    (hx : x ∈ ψ.source) (hcentre : ψ x = 0) (hend : ∀ t, output t = x)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in atBot, ∀ t ∈ T,
      stripMap u.map (s, t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (s, t))‖ ≤ r := by
  have hn : ψ.source ∩ ψ ⁻¹' ball (0 : V) r ∈ 𝓝 x :=
    inter_mem (ψ.open_source.mem_nhds hx)
      ((ψ.toOpenPartialHomeomorph.continuousAt hx).preimage_mem_nhds
        (isOpen_ball.mem_nhds (by
          change ψ x ∈ ball (0 : V) r
          rw [hcentre]
          exact mem_ball_self hr)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_stripMap_atBot u.map) δ hδ
  filter_upwards [hu] with s hs t _
  have hnear : stripMap u.map (s, t) ∈ ball x δ := by
    simpa only [stripMap, u.atOutput, hend, mem_ball, dist_comm] using hs (chordParameter t)
  exact ⟨(hsub hnear).1, (by simpa only [mem_preimage, mem_ball, dist_zero_right]
    using (hsub hnear).2 : ‖ψ (stripMap u.map (s, t))‖ < r).le⟩


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Ordinary end data provide uniform bounds for every continuation slice
on which the actual data agree. The constants are obtained from compactness
and tameness, rather than supplied as analytic hypotheses. -/
theorem exists_integral_continuation_chartSlice_speedSq_bound
    (hω : form.IsNondegenerate) (D₀ : StripData form)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {K : Set V} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (u : ContinuationStrip D lower upper input output) (s : ℝ),
        D.AgreesOnSlice D₀ s →
        (∀ t ∈ T, stripMap u.map (s, t) ∈ ψ.source) →
        (∀ t ∈ T, ψ (stripMap u.map (s, t)) ∈ K) →
        IntegrableOn (fun t ↦ continuationDensity D u.map (s, t)) T →
        (∫ t in T, ‖derivWithin (stripCapSlice ψ (stripMap u.map) s) T t‖ ^ 2) ≤
          2 * A * u.sliceEnergy s + 2 * B ^ 2 := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_native_chart_tame_hamiltonian_bounds (D := D₀) hω ψ hK hKψ
  refine ⟨A, B, hA, hB, ?_⟩
  intro u s hmatch hψ hKmap hE
  apply u.integral_chartSlice_speedSq_le ψ hψ _ _ hE
  · intro t ht v
    rw [hmatch.2 t _]
    exact (hbound t (Ioo_subset_Icc_self ht) _
      (hψ t (Ioo_subset_Icc_self ht)) (hKmap t (Ioo_subset_Icc_self ht))).1 v
  · intro t ht
    rw [show (fun x ↦ D.hamiltonian ((s, t), x)) =
      (fun x ↦ D₀.hamiltonian (t, x)) from funext (hmatch.1 t)]
    exact (hbound t (Ioo_subset_Icc_self ht) _
      (hψ t (Ioo_subset_Icc_self ht)) (hKmap t (Ioo_subset_Icc_self ht))).2

/-- Small actual chart values and bounded native slice energies suffice for
vanishing manifold cap areas. The squared-speed bound is derived here from
the Floer equation, tameness, and compactness of a fixed chart ball. -/
theorem ContinuationStrip.tendsto_chartCap_area_zero_of_small_values (u : ContinuationStrip D lower upper input output)
    (hω : form.IsNondegenerate) (D₀ : StripData form) {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hcentre : (0 : V) ∈ ψ.target)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {α : Type*} {l : Filter α} {a : α → ℝ} {C : ℝ}
    (hsmall : ∀ r > 0, ∀ᶠ i in l, ∀ t ∈ T,
      stripMap u.map (a i, t) ∈ ψ.source ∧ ‖ψ (stripMap u.map (a i, t))‖ ≤ r)
    (hmatch : ∀ᶠ i in l, D.AgreesOnSlice D₀ (a i))
    (hE : ∀ᶠ i in l, IntegrableOn (fun t ↦ continuationDensity D u.map (a i, t)) T)
    (hbound : ∀ᶠ i in l, u.sliceEnergy (a i) ≤ C) :
    Tendsto (fun i ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψ (stripMap u.map) (a i)) z) l (𝓝 0) := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hcentre)
  let K := closedBall (0 : V) (R / 2)
  have hKψ : K ⊆ ψ.target :=
    (closedBall_subset_ball (half_lt_self hR)).trans hball
  obtain ⟨A, B, hA, _, hspeed⟩ :=
    exists_integral_continuation_chartSlice_speedSq_bound (D := D) hω D₀ ψ (isCompact_closedBall _ _) hKψ
  let C₁ := 2 * A * max C 0 + 2 * B ^ 2
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let k := (‖σ.toBilinForm.toContinuousBilinearMap‖ / 4) * (1 + C₁)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := min (R / 4) (ε / (k + 1))
  have hr : 0 < r := lt_min (div_pos hR (by norm_num)) (div_pos hε (by positivity))
  have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
  have hrK : r ≤ R / 2 := (min_le_left _ _).trans (by linarith)
  have hkr : k * r < ε := by
    calc
      _ < (k + 1) * r := mul_lt_mul_of_pos_right (lt_add_one k) hr
      _ ≤ (k + 1) * (ε / (k + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε := by field_simp [ne_of_gt (show 0 < k + 1 by positivity)]
  filter_upwards [hsmall r hr, hmatch, hE, hbound] with i hi hmi hEi hbi
  have hs : ∀ t ∈ T, stripMap u.map (a i, t) ∈ ψ.source := fun t ht ↦ (hi t ht).1
  have hv : ∀ t ∈ T, ‖ψ (stripMap u.map (a i, t))‖ ≤ r := fun t ht ↦ (hi t ht).2
  have hKi : ∀ t ∈ T, ψ (stripMap u.map (a i, t)) ∈ K := by
    intro t ht
    exact mem_closedBall_zero_iff.mpr ((hv t ht).trans hrK)
  have hsi : (∫ t in T,
      ‖derivWithin (stripCapSlice ψ (stripMap u.map) (a i)) T t‖ ^ 2) ≤ C₁ :=
    (hspeed u (a i) hmi hs hKi hEi).trans (by
      dsimp [C₁]
      gcongr
      exact hbi.trans (le_max_left _ _))
  have hu : ContMDiffOn IR I 2 (stripMap u.map) ((univ : Set ℝ) ×ˢ T) :=
    (u.smooth.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).mono (fun _ hz ↦ hz.2)
  have hcap := abs_integral_stripChartCap_le_radius_mul_speedSq ψ hform
    hu hs hball hr.le hrR hv
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt (hcap.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl 1) hsi) (by positivity)))
  convert hkr using 1
  dsimp [k]
  ring

/-- Finite energy and the native continuous compactification construct
exhausting cuts with vanishing actual Darboux cap areas at both constant ends. -/
theorem ContinuationStrip.exists_vanishing_end_chartCaps (u : ContinuationStrip D lower upper input output)
    (hω : form.IsNondegenerate) (DMinus DPlus : StripData form)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w)) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      (∀ n, a n ≤ -(n : ℝ) ∧ (n : ℝ) ≤ b n) ∧
      Tendsto (fun n ↦ ∫ z in unitSquare,
        planeAreaDensity form.val (stripChartCap ψMinus (stripMap u.map) (a n)) z) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ z in unitSquare,
        planeAreaDensity form.val (stripChartCap ψPlus (stripMap u.map) (b n)) z) atTop (𝓝 0) := by
  obtain ⟨a, b, ha, hb, hcuts⟩ := u.exists_energy_controlled_cuts zero_lt_one
  refine ⟨a, b, ha, hb, fun n ↦ ⟨(hcuts n).1, (hcuts n).2.1⟩, ?_, ?_⟩
  · apply u.tendsto_chartCap_area_zero_of_small_values hω DMinus ψMinus
      (by simpa only [hcentreMinus] using ψMinus.map_source hxMinus) hformMinus
      (C := 1)
    · intro r hr
      exact ha.eventually (u.eventually_chart_small_atOutput ψMinus hxMinus hcentreMinus hendMinus hr)
    · exact ha.eventually hdataMinus
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.1
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.2.2.1
  · apply u.tendsto_chartCap_area_zero_of_small_values hω DPlus ψPlus
      (by simpa only [hcentrePlus] using ψPlus.map_source hxPlus) hformPlus
      (C := 1)
    · intro r hr
      exact hb.eventually (u.eventually_chart_small_atInput ψPlus hxPlus hcentrePlus hendPlus hr)
    · exact hb.eventually hdataPlus
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.2.1
    · exact Eventually.of_forall fun n ↦ (hcuts n).2.2.2.2.2

end JainFirst.Floer
