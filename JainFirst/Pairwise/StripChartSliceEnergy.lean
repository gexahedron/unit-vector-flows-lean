module

public import JainFirst.Pairwise.StripCapsSmallArea
public import JainFirst.Pairwise.StripEnergySlices
import all JainFirst.Pairwise.StripEnergySlices
public import JainFirst.Pairwise.StripFixedChartTaming
public import JainFirst.Floer.StripEscapeNative
import all JainFirst.Floer.StripCore
import all JainFirst.StripCapsChart
import TauCeti.Geometry.Manifold.VectorField.Regularity
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Basic.Real.Basic

/-!
# Native Hamiltonian slice estimates in a fixed chart

The actual Floer equation bounds the squared coordinate speed of a vertical
slice by its energy and a fixed Hamiltonian term. On a compact chart region,
tameness and smoothness supply the constants. These bounds apply directly to
the given strip; no Hamiltonian flow or moving boundary is introduced.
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

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The pointwise vertical estimate needs the target map to be smooth only
near the actual strip point. In particular it applies to a partial chart. -/
theorem Strip.vertical_deriv_sq_le_of_contMDiffAt (u : Strip D input output) {ι : M → F}
    {A B : ℝ} {z : ℝ × ℝ}
    (hι : ContMDiffAt I 𝓘(ℝ, F) 1 ι (stripMap u.map z))
    (hz : z ∈ openStrip)
    (hA : ∀ v : TangentSpace I (stripMap u.map z),
      ‖mvfderiv I ι (stripMap u.map z)
        (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v)‖ ^ 2 ≤
      A * form.eval₂ (stripMap u.map z) v
        (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v))
    (hB : ‖mvfderiv I ι (stripMap u.map z)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u.map z))‖ ≤ B) :
    ‖deriv (fun t ↦ ι (stripMap u.map (z.1, t))) z.2‖ ^ 2 ≤
      2 * A * stripDensity D u.map z + 2 * B ^ 2 := by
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
      stripTimeDerivative D u.map z +
        form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u.map z) := by
    simp only [stripTimeDerivative, sub_add_cancel]
  rw [hv, hchain, htime, map_add, u.timeDerivative_eq_complexStructure hz]
  have hsq := hA (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))
  rw [← u.density_eq_tame_square hz] at hsq
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hn := norm_add_le
    (mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))))
    (mvfderiv I ι (stripMap u.map z)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u.map z)))
  have hsquare := sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) hB0) |>.2 (hn.trans (add_le_add le_rfl hB))
  nlinarith [sq_nonneg
    (‖mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0)))‖ - B),
    norm_nonneg (mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))))]


/-- The native pointwise estimate integrates over a genuine closed coordinate
slice. Only integrability of the actual Floer density on that slice is needed. -/
theorem Strip.integral_chartSlice_speedSq_le (u : Strip D input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) {s A B : ℝ}
    (hψ : ∀ t ∈ T, stripMap u.map (s, t) ∈ ψ.source)
    (hA : ∀ t ∈ Tᵒ, ∀ v : TangentSpace I (stripMap u.map (s, t)),
      ‖mvfderiv I ψ (stripMap u.map (s, t))
        (D.complexStructure.tangentEndomorphism (t, stripMap u.map (s, t)) v)‖ ^ 2 ≤
      A * form.eval₂ (stripMap u.map (s, t)) v
        (D.complexStructure.tangentEndomorphism (t, stripMap u.map (s, t)) v))
    (hB : ∀ t ∈ Tᵒ, ‖mvfderiv I ψ (stripMap u.map (s, t))
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (t, x))
        (stripMap u.map (s, t)))‖ ≤ B)
    (hE : IntegrableOn (fun t ↦ stripDensity D u.map (s, t)) T) :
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
        2 * A * stripDensity D u.map (s, t) + 2 * B ^ 2 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    have hψt : ContMDiffAt I 𝓘(ℝ, F) 1 ψ (stripMap u.map (s, t)) :=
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
  simpa only [Strip.sliceEnergy, integral_Icc_eq_integral_Ioo] using hI


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The actual Hamiltonian vector field read through a partial chart. -/
def chartHamiltonianVectorField
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (q : ℝ × F) : F :=
  mfderiv I 𝓘(ℝ, F) ψ (ψ.symm q.2)
    (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (q.1, x)) (ψ.symm q.2))

omit [FiniteDimensional ℝ F] in
/-- Smooth native Hamiltonian data give a continuous coordinate vector field
jointly in time and the coordinate value. -/
theorem continuousOn_chartHamiltonianVectorField (hω : form.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) :
    ContinuousOn (chartHamiltonianVectorField (D := D) ψ) (univ ×ˢ ψ.target) := by
  let U := (univ : Set ℝ) ×ˢ ψ.target
  let x (q : ℝ × F) := ψ.symm q.2
  have hx : ContinuousOn x U :=
    ψ.symm.contMDiffOn.continuousOn.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (uncurry (fun t x ↦ D.hamiltonian (t, x))) :=
    D.hamiltonian.contMDiff.of_le (by simp)
  have hX := (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hH).continuous
  let X (q : ℝ × F) : TangentSpace I (x q) :=
    form.hamiltonianVectorField (fun y ↦ D.hamiltonian (q.1, y)) (x q)
  have hbundle : ContinuousOn (fun q ↦ (⟨x q, X q⟩ : TangentBundle I M)) U :=
    hX.comp_continuousOn (continuous_fst.continuousOn.prodMk hx)
  have hψ := ψ.contMDiffOn.continuousOn_tangentMapWithin (by simp)
    ψ.open_source.uniqueMDiffOn
  have hpush : ContinuousOn (fun q : ℝ × F ↦
      (⟨ψ (x q), mfderiv I 𝓘(ℝ, F) ψ (x q) (X q)⟩ : TangentBundle 𝓘(ℝ, F) F)) U := by
    apply (hψ.comp hbundle (fun _ hq ↦ ψ.map_target hq.2)).congr
    intro q hq
    change (⟨ψ (x q), mfderiv I 𝓘(ℝ, F) ψ (x q) (X q)⟩ : TangentBundle 𝓘(ℝ, F) F) =
      ⟨ψ (x q), mfderivWithin I 𝓘(ℝ, F) ψ ψ.source (x q) (X q)⟩
    have hq' : x q ∈ ψ.source := ψ.map_target hq.2
    rw [mfderivWithin_of_mem_nhds (ψ.open_source.mem_nhds hq')]
  exact ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F) (n := 0)).continuous).comp_continuousOn hpush

/-- A compact chart region supplies all constants in the native vertical
estimate. Applying tameness to `J v` avoids a separate bound for `J`. -/
theorem exists_native_chart_tame_hamiltonian_bounds (hω : form.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    {K : Set F} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ t ∈ T, ∀ x ∈ ψ.source, ψ x ∈ K →
        (∀ v : TangentSpace I x,
          ‖mvfderiv I ψ x (D.complexStructure.tangentEndomorphism (t, x) v)‖ ^ 2 ≤
            A * form.eval₂ x v (D.complexStructure.tangentEndomorphism (t, x) v)) ∧
        ‖mvfderiv I ψ x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x)‖ ≤ B := by
  obtain ⟨c, hc, hcoercive⟩ := FixedChart.exists_stripChart_uniform_taming D ψ hK hKψ
  obtain ⟨b, hb⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((continuousOn_chartHamiltonianVectorField (D := D) hω ψ).mono
      (prod_mono (subset_univ _) hKψ))
  refine ⟨1 / c, max 1 b, div_pos one_pos hc,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht x hx hxK
  constructor
  · intro v
    have h := hcoercive t ht (ψ x) hxK
      (mfderiv I 𝓘(ℝ, F) ψ x (D.complexStructure.tangentEndomorphism (t, x) v))
    rw [FixedChart.chordEndChartStructure_mfderiv D.complexStructure ψ t hx,
      boundaryChartForm_apply_mfderiv form ψ hx,
      D.complexStructure.tangentEndomorphism_apply_apply,
      SmoothBundleForm.eval₂_neg_right,
      SmoothBundleForm.eval₂_swap form x, neg_neg] at h
    rw [div_mul_eq_mul_div, one_mul]
    apply (le_div_iff₀ hc).2
    simpa [mvfderiv, NormedSpace.fromTangentSpace, tangentSpaceCastModel, mul_comm] using h
  · have h := (hb (t, ψ x) ⟨ht, hxK⟩).trans (le_max_right 1 b)
    dsimp only [chartHamiltonianVectorField] at h
    rw [show ψ.symm (ψ x) = x from ψ.left_inv hx] at h
    exact h

/-- Every integrable actual density slice in a fixed compact chart region
has bounded squared coordinate speed, with constants independent of the strip. -/
theorem exists_integral_native_chartSlice_speedSq_bound (hω : form.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞)
    {K : Set F} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ {input output : HamiltonianChord D L₀ L₁} (u : Strip D input output) (s : ℝ),
        (∀ t ∈ T, stripMap u.map (s, t) ∈ ψ.source) →
        (∀ t ∈ T, ψ (stripMap u.map (s, t)) ∈ K) →
        IntegrableOn (fun t ↦ stripDensity D u.map (s, t)) T →
        (∫ t in T, ‖derivWithin (stripCapSlice ψ (stripMap u.map) s) T t‖ ^ 2) ≤
          2 * A * u.sliceEnergy s + 2 * B ^ 2 := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    exists_native_chart_tame_hamiltonian_bounds (D := D) hω ψ hK hKψ
  refine ⟨A, B, hA, hB, ?_⟩
  intro input output u s hψ hKmap hE
  exact u.integral_chartSlice_speedSq_le ψ hψ
    (fun t ht ↦ (hbound t (Ioo_subset_Icc_self ht) _
      (hψ t (Ioo_subset_Icc_self ht)) (hKmap t (Ioo_subset_Icc_self ht))).1)
    (fun t ht ↦ (hbound t (Ioo_subset_Icc_self ht) _
      (hψ t (Ioo_subset_Icc_self ht)) (hKmap t (Ioo_subset_Icc_self ht))).2) hE

end JainFirst.Floer
