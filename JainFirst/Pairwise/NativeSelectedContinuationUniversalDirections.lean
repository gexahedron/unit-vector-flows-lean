module

public import JainFirst.Unconditional.ContinuationData.PerturbationCore
public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Permitted Hamiltonian directions in the actual parameter range

The retained admissible family approximates each permitted source-supported
Hamiltonian direction uniformly. All approximants have the same compact source
support. This turns the uniform approximation into convergence in the actual
weighted equation target, using the readout of the original parameter block.
No auxiliary parameter operator or new perturbation family is selected.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationUniversal

open Analysis Floer Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

section CompactSupportBounds

variable {V : Type} [NormedAddCommGroup V] {Ω : Opens ℂ} {p : ℝ≥0∞}

private theorem memLp_and_eLpNorm_le_on_sourceCore
    (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    {f : ℂ → V} (hf : ContinuousOn f Ω)
    (hzero : ∀ z, z ∉ closure sourceCore → f z = 0)
    {M : ℝ} (hbound : ∀ z ∈ closure sourceCore, ‖f z‖ ≤ M) :
    MemLp f p (volume.restrict Ω) ∧
      eLpNorm f p (volume.restrict Ω) ≤
        (volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M := by
  have hC : MeasurableSet (closure sourceCore) := isCompact_closure_sourceCore.measurableSet
  have hind : f = (closure sourceCore).indicator f := by
    funext z
    by_cases hz : z ∈ closure sourceCore
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hzero z hz]
  have heq : eLpNorm f p (volume.restrict Ω) =
      eLpNorm f p (volume.restrict (closure sourceCore)) := by
    conv_lhs => rw [hind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hC.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hΩ]
  have hle : eLpNorm f p (volume.restrict Ω) ≤
      (volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M := by
    rw [heq]
    have h := eLpNorm_le_of_ae_bound (μ := volume.restrict (closure sourceCore)) (p := p)
      (C := M) ((hf.mono hΩ).aestronglyMeasurable hC)
      (ae_restrict_of_forall_mem hC fun z hz ↦ hbound z hz)
    simpa only [Measure.restrict_apply_univ, mul_comm] using h
  have hvol : volume (closure sourceCore) < ⊤ := isCompact_closure_sourceCore.measure_lt_top
  have hfin : eLpNorm f p (volume.restrict Ω) < ⊤ := by
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hvol.ne
  exact ⟨hfin, hle⟩

variable [NormedSpace ℝ V] [Fact (1 ≤ p)]

omit [NormedSpace ℝ V] [Fact (1 ≤ p)] in
private theorem norm_toLp_le_on_sourceCore
    (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    {f : ℂ → V} (hf : ContinuousOn f Ω)
    (hzero : ∀ z, z ∉ closure sourceCore → f z = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ closure sourceCore, ‖f z‖ ≤ M)
    (hmem : MemLp f p (volume.restrict Ω)) :
    ‖hmem.toLp f‖ ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * M := by
  have hle := (memLp_and_eLpNorm_le_on_sourceCore (p := p) hΩ hf hzero hbound).2
  have hvol : volume (closure sourceCore) < ⊤ := isCompact_closure_sourceCore.measure_lt_top
  have hpow : (volume (closure sourceCore)) ^ p.toReal⁻¹ ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hvol.ne).ne
  have hprod : (volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top hpow ENNReal.ofReal_ne_top
  rw [Lp.norm_toLp]
  calc (eLpNorm f p (volume.restrict Ω)).toReal
      ≤ ((volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono hprod hle
    _ = (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * M := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM]

end CompactSupportBounds

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O Ktarget : Set M}
  {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every allowed localized Hamiltonian direction belongs to the closure of
the range of the actual parameter block. The input identifies that block with
its physical Hamiltonian readout; range density itself is proved here from the
original admissible family's approximation and common support properties. -/
theorem exists_HamiltonianDirection_mem_closure_range
    (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O Ktarget)
    (hΩCore : closure sourceCore ⊆ (Ω : Set ℂ))
    (u : C(Square, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω)
    (B : Λ →L[ℝ] Lp V p (volume.restrict Ω))
    (hB : ∀ b : Λ, B b =ᵐ[volume.restrict Ω] fun z ↦
      κ z • frame z (continuationHamiltonianDirection D₀ u (F.perturbation b) (ρ z)))
    {W : Set ℂ} (hW : IsOpen W) (hWsub : W ⊆ sourceCore)
    (hVisit : ∀ z ∈ W, stripMap u (ρ z) ∈ O)
    (K : ContinuationHamiltonian I M)
    (hKc : HasCompactSupport (K : Point × M → ℝ))
    (hKW : tsupport (K : Point × M → ℝ) ⊆ (ρ '' W) ×ˢ univ) :
    ∃ y : Lp V p (volume.restrict Ω), y ∈ closure (range B) ∧
      y =ᵐ[volume.restrict Ω] fun z ↦
        κ z • frame z (continuationHamiltonianDirection D₀ u K (ρ z)) := by
  have hu : Continuous (stripMap u) := u.continuous.comp
    ((continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  let param (b : Λ) (z : ℂ) : V :=
    κ z • frame z (continuationHamiltonianDirection D₀ u (F.perturbation b) (ρ z))
  let g (z : ℂ) : V := κ z • frame z (continuationHamiltonianDirection D₀ u K (ρ z))
  have hparam_cont (b : Λ) : ContinuousOn (param b) Ω :=
    hκ.smul (hframe _ (((continuous_continuationHamiltonianDirection hω D₀ u
      (F.perturbation b) hu).comp (ρ).continuous).continuousOn))
  have hg_cont : ContinuousOn g Ω :=
    hκ.smul (hframe _ (((continuous_continuationHamiltonianDirection hω D₀ u K hu).comp
      (ρ).continuous).continuousOn))
  have hg_zero : ∀ z, z ∉ closure sourceCore → g z = 0 := by
    intro z hz
    have hnot : ρ z ∉ ρ '' W := by
      rintro ⟨z', hz', heq⟩
      exact hz (subset_closure (hWsub ((ρ).injective heq ▸ hz')))
    have hfun : (fun x : M ↦ K (ρ z, x)) = fun _ ↦ 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hKW h).1
    dsimp only [g]
    unfold continuationHamiltonianDirection
    rw [hfun, form.hamiltonianVectorField_const, Pi.zero_apply, map_zero, map_zero, smul_zero]
  obtain ⟨Mg, hMg⟩ :=
    isCompact_closure_sourceCore.exists_bound_of_continuousOn (hg_cont.mono hΩCore)
  have hg_mem : MemLp g p (volume.restrict Ω) :=
    (memLp_and_eLpNorm_le_on_sourceCore hΩCore hg_cont hg_zero hMg).1
  let y : Lp V p (volume.restrict Ω) := hg_mem.toLp g
  refine ⟨y, ?_, hg_mem.coeFn_toLp⟩
  obtain ⟨b, hb⟩ := F.dense_directions hΩCore hW hWsub u hVisit frame hframe K hKc hKW
  obtain ⟨_, _, hzero⟩ := F.frame_direction_bound hΩCore u frame hframe
  obtain ⟨Mκ, hMκ⟩ :=
    isCompact_closure_sourceCore.exists_bound_of_continuousOn (hκ.mono hΩCore)
  have htend : Tendsto (fun n ↦ B (b n)) atTop (𝓝 y) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let α : ℝ := (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * max Mκ 0 + 1
    have hα : 0 < α := by
      dsimp only [α]
      have hpow : 0 ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      linarith [mul_nonneg hpow (le_max_right Mκ 0)]
    filter_upwards [hb (ε / α) (div_pos hε hα)] with n hn
    rw [dist_eq_norm]
    let diff (z : ℂ) : V := param (b n) z - g z
    have hdiff_cont : ContinuousOn diff Ω := (hparam_cont (b n)).sub hg_cont
    have hdiff_zero : ∀ z, z ∉ closure sourceCore → diff z = 0 := by
      intro z hz
      dsimp only [diff, param]
      rw [(hzero (b n) z).1 hz, map_zero, smul_zero, hg_zero z hz, sub_zero]
    have hparam_mem : MemLp (param (b n)) p (volume.restrict Ω) :=
      (memLp_congr_ae (hB (b n))).1 (Lp.memLp (B (b n)))
    have hdiff_mem : MemLp diff p (volume.restrict Ω) := hparam_mem.sub hg_mem
    have hEq : B (b n) - y = hdiff_mem.toLp diff := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (B (b n)) y, hB (b n), hg_mem.coeFn_toLp,
        hdiff_mem.coeFn_toLp] with z hsub hBz hy hd
      rw [hsub, Pi.sub_apply, hBz, hy, hd]
    rw [hEq]
    have hle := norm_toLp_le_on_sourceCore hΩCore hdiff_cont hdiff_zero
      (show 0 ≤ max Mκ 0 * (ε / α) from
        mul_nonneg (le_max_right _ _) (div_pos hε hα).le)
      (fun z hz ↦ by
        dsimp only [diff, param, g]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        have hκz : |κ z| ≤ max Mκ 0 :=
          (show |κ z| ≤ Mκ by simpa only [Real.norm_eq_abs] using hMκ z hz).trans (le_max_left _ _)
        exact mul_le_mul hκz (hn z (hΩCore hz)).le (norm_nonneg _) (le_max_right _ _))
      hdiff_mem
    calc ‖hdiff_mem.toLp diff‖
        ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * (max Mκ 0 * (ε / α)) := hle
      _ = ((volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * max Mκ 0) * (ε / α) := by ring
      _ < α * (ε / α) := by
        apply mul_lt_mul_of_pos_right _ (div_pos hε hα)
        dsimp only [α]
        linarith
      _ = ε := mul_div_cancel₀ ε hα.ne'
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨b n, rfl⟩)

end JainFirst.Pairwise.NativeSelectedContinuationUniversal
