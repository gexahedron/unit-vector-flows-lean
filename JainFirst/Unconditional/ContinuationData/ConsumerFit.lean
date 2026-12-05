module

public import JainFirst.Unconditional.ContinuationData.Main
public import JainFirst.Pairwise.HamiltonianImageContinuationUniversal
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Consumer-fit bridges for `continuation-data`

Connects `AdmissibleContinuationFamily` (and its compact and moving-boundary cylindrical
specializations) directly to the downstream analytic consumers:

1. **`hilbertParameterMap`**: constructs the bounded linear parameter linearization
   `B : HilbertParameters →L[ℝ] Lp V p (volume.restrict Ω)` from `frame_direction_bound` and exact
   linearity of `perturbation`.
2. **`surjective_universal_of_admissibleContinuationFamily`** (plus `surjective_universal_compact`
   and `surjective_universal_cylindrical`): discharges the dense-direction approximation premise of
   `surjective_continuationWeightedUniversal_of_hamiltonianDirections`, yielding surjectivity of the
   universal operator `L.coprod B`. In the cylindrical case, `free_region_visit` automatically
   supplies the nonempty open window `W_u ⊆ sourceCore`.
3. **`escaping_end_window_of_admissible`**: connects `exact_negative` and `exact_positive` to
   `ContinuationStrip.compactStripShift_equation_onEnd` and
   `ContinuationStrip.compactStripShift_integral_density_le_energy` for every `b : HilbertParameters`.
4. **`uniform_energy_bound_on_ball_of_admissible`**: connects the linear curvature cost bound to
   `ContinuationStrip.energy_eq_of_area_limit`, producing one uniform energy allowance across every
   closed ball `closedBall (0 : HilbertParameters) R_ball` and every compact target subset.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "ρ" => Complex.equivRealProdCLM
local notation "Λ" => HilbertParameters

/-! ## Compact-support `Lp` estimate helper -/

section LpHelper

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [NormedSpace ℝ V] [Fact (1 ≤ p)] in
private theorem memLp_and_eLpNorm_le_of_support_closure_sourceCore
    (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    {f : ℂ → V} (hf_cont : ContinuousOn f Ω)
    (hf_zero : ∀ z, z ∉ closure sourceCore → f z = 0)
    {M : ℝ} (_hM : 0 ≤ M) (hf_bound : ∀ z ∈ closure sourceCore, ‖f z‖ ≤ M) :
    MemLp f p (volume.restrict Ω) ∧
      eLpNorm f p (volume.restrict Ω) ≤
        (volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M := by
  have hK_meas : MeasurableSet (closure sourceCore) := isCompact_closure_sourceCore.measurableSet
  have hind : f = (closure sourceCore).indicator f := by
    funext z
    by_cases hz : z ∈ closure sourceCore
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hf_zero z hz]
  have heLp_eq : eLpNorm f p (volume.restrict Ω) =
      eLpNorm f p (volume.restrict (closure sourceCore)) := by
    conv_lhs => rw [hind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK_meas.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hΩ]
  have hbound : eLpNorm f p (volume.restrict (closure sourceCore)) ≤
      (volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M := by
    have h := eLpNorm_le_of_ae_bound (μ := volume.restrict (closure sourceCore)) (p := p)
      (C := M) (f := f) ((hf_cont.mono hΩ).aestronglyMeasurable hK_meas)
      (ae_restrict_of_forall_mem hK_meas fun z hz ↦ hf_bound z hz)
    simpa only [Measure.restrict_apply_univ, mul_comm] using h
  have hle : eLpNorm f p (volume.restrict Ω) ≤
      (volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M :=
    heLp_eq ▸ hbound
  have hvol_lt : volume (closure sourceCore) < ⊤ := isCompact_closure_sourceCore.measure_lt_top
  have hfin : eLpNorm f p (volume.restrict Ω) < ⊤ := by
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hvol_lt.ne
  exact ⟨hfin, hle⟩

omit [NormedSpace ℝ V] [Fact (1 ≤ p)] in
private theorem norm_toLp_le_of_support_closure_sourceCore
    (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    {f : ℂ → V} (hf_cont : ContinuousOn f Ω)
    (hf_zero : ∀ z, z ∉ closure sourceCore → f z = 0)
    {M : ℝ} (hM : 0 ≤ M) (hf_bound : ∀ z ∈ closure sourceCore, ‖f z‖ ≤ M)
    (hf_mem : MemLp f p (volume.restrict Ω)) :
    ‖hf_mem.toLp f‖ ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * M := by
  have hle := (memLp_and_eLpNorm_le_of_support_closure_sourceCore (p := p) hΩ hf_cont hf_zero
    hM hf_bound).2
  have hvol_lt : volume (closure sourceCore) < ⊤ := isCompact_closure_sourceCore.measure_lt_top
  have hpow_ne : (volume (closure sourceCore)) ^ p.toReal⁻¹ ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hvol_lt.ne).ne
  have hprod_ne : (volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top hpow_ne ENNReal.ofReal_ne_top
  rw [Lp.norm_toLp]
  calc (eLpNorm f p (volume.restrict Ω)).toReal
      ≤ ((volume (closure sourceCore)) ^ p.toReal⁻¹ * ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono hprod_ne hle
    _ = ((volume (closure sourceCore)) ^ p.toReal⁻¹).toReal * (ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mul
    _ = (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * M := by
        rw [ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM]

end LpHelper

/-! ## Bounded linear parameter map `HilbertParameters →L[ℝ] Lp V p (volume.restrict Ω)` -/

section ParameterMap

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Opens ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Pointwise weighted Hamiltonian parameter section along `u` in the trivialization `frame`. -/
def hilbertParameterSection
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (κ : ℂ → ℝ) (b : Λ) (z : ℂ) : V :=
  κ z • frame z (continuationHamiltonianDirection D₀ u (F.perturbation b) (ρ z))

omit [FiniteDimensional ℝ E] in
private theorem hilbertParameterSection_add
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (κ : ℂ → ℝ) (b₁ b₂ : Λ) (z : ℂ) :
    hilbertParameterSection F u frame κ (b₁ + b₂) z =
      hilbertParameterSection F u frame κ b₁ z + hilbertParameterSection F u frame κ b₂ z := by
  unfold hilbertParameterSection continuationHamiltonianDirection
  have hfun : (fun x : M ↦ F.perturbation (b₁ + b₂) (ρ z, x)) =
      (fun x ↦ F.perturbation b₁ (ρ z, x)) + (fun x ↦ F.perturbation b₂ (ρ z, x)) :=
    funext fun x ↦ F.perturbation_add b₁ b₂ (ρ z, x)
  have hd1 : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ F.perturbation b₁ (ρ z, x)) (stripMap u (ρ z)) :=
    ((F.perturbation b₁).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have hd2 : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ F.perturbation b₂ (ρ z, x)) (stripMap u (ρ z)) :=
    ((F.perturbation b₂).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  rw [hfun, form.hamiltonianVectorField_add hd1 hd2, map_add, map_add, smul_add]

omit [FiniteDimensional ℝ E] in
private theorem hilbertParameterSection_smul
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (κ : ℂ → ℝ) (r : ℝ) (b : Λ) (z : ℂ) :
    hilbertParameterSection F u frame κ (r • b) z =
      r • hilbertParameterSection F u frame κ b z := by
  unfold hilbertParameterSection continuationHamiltonianDirection
  have hfun : (fun x : M ↦ F.perturbation (r • b) (ρ z, x)) =
      r • (fun x ↦ F.perturbation b (ρ z, x)) :=
    funext fun x ↦ F.perturbation_smul r b (ρ z, x)
  rw [hfun, form.hamiltonianVectorField_const_smul, map_smul, map_smul, smul_comm]

private theorem hilbertParameterSection_continuousOn (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (b : Λ) :
    ContinuousOn (hilbertParameterSection F u frame κ b) Ω := by
  have hu_cont : Continuous (stripMap u) :=
    u.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
      ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd))
  have hdir : ContinuousOn (fun z ↦
      frame z (continuationHamiltonianDirection D₀ u (F.perturbation b) (ρ z))) Ω :=
    hframe _ (((continuous_continuationHamiltonianDirection hω D₀ u (F.perturbation b) hu_cont).comp
      (ρ).continuous).continuousOn)
  exact hκ.smul hdir

omit [Fact (1 ≤ p)] in
theorem hilbertParameterSection_memLp (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (b : Λ) :
    MemLp (hilbertParameterSection F u frame κ b) p (volume.restrict Ω) := by
  obtain ⟨C, hC0, hC⟩ := F.frame_direction_bound hΩ u frame hframe
  obtain ⟨M_κ, hMκ⟩ := isCompact_closure_sourceCore.exists_bound_of_continuousOn (hκ.mono hΩ)
  refine (memLp_and_eLpNorm_le_of_support_closure_sourceCore (p := p) hΩ
    (hilbertParameterSection_continuousOn hω F u frame hframe hκ b)
    (fun z hz ↦ by
      unfold hilbertParameterSection
      rw [(hC b z).1 hz, map_zero, smul_zero])
    (show 0 ≤ max M_κ 0 * (C * ‖b‖) by positivity)
    (fun z hz ↦ ?_)).1
  unfold hilbertParameterSection
  rw [norm_smul, Real.norm_eq_abs]
  have h1_0 : |κ z| ≤ M_κ := by simpa only [Real.norm_eq_abs] using hMκ z hz
  have h1 : |κ z| ≤ max M_κ 0 := h1_0.trans (le_max_left _ _)
  exact mul_le_mul h1 ((hC b z).2 (hΩ hz)) (norm_nonneg _) (le_max_right _ _)

/-- The bounded linear parameter linearization `HilbertParameters →L[ℝ] Lp V p (volume.restrict Ω)`
realized by an `AdmissibleContinuationFamily`. -/
def hilbertParameterMap (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) :
    Λ →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) := by
  let hmem (b : Λ) : MemLp (hilbertParameterSection F u frame κ b) p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) :=
    hilbertParameterSection_memLp (p := p) hω F hΩ u frame hframe hκ b
  let lin : Λ →ₗ[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)) :=
    { toFun := fun b ↦ (hmem b).toLp (hilbertParameterSection F u frame κ b)
      map_add' := fun b₁ b₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(hmem (b₁ + b₂)).coeFn_toLp,
          Lp.coeFn_add ((hmem b₁).toLp (hilbertParameterSection F u frame κ b₁))
            ((hmem b₂).toLp (hilbertParameterSection F u frame κ b₂)),
          (hmem b₁).coeFn_toLp, (hmem b₂).coeFn_toLp] with z hz hadd h1 h2
        rw [hz, hadd, Pi.add_apply, h1, h2]
        exact hilbertParameterSection_add F u frame κ b₁ b₂ z
      map_smul' := fun r b ↦ by
        rw [Lp.ext_iff]
        filter_upwards [(hmem (r • b)).coeFn_toLp,
          Lp.coeFn_smul r ((hmem b).toLp (hilbertParameterSection F u frame κ b)),
          (hmem b).coeFn_toLp] with z hz hsmul h1
        rw [hz, RingHom.id_apply, hsmul, Pi.smul_apply, h1]
        exact hilbertParameterSection_smul F u frame κ r b z }
  let C_frame : ℝ := Classical.choose (F.frame_direction_bound hΩ u frame hframe)
  have hC_spec := Classical.choose_spec (F.frame_direction_bound hΩ u frame hframe)
  let M_κ : ℝ := Classical.choose (isCompact_closure_sourceCore.exists_bound_of_continuousOn (hκ.mono hΩ))
  have hMκ_spec := Classical.choose_spec (isCompact_closure_sourceCore.exists_bound_of_continuousOn (hκ.mono hΩ))
  let C_op : ℝ := (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * (max M_κ 0 * C_frame)
  exact lin.mkContinuous C_op (fun b ↦ by
    have hnorm := norm_toLp_le_of_support_closure_sourceCore (p := p) hΩ
      (hilbertParameterSection_continuousOn hω F u frame hframe hκ b)
      (fun z hz ↦ by
        unfold hilbertParameterSection
        rw [(hC_spec.2 b z).1 hz, map_zero, smul_zero])
      (show 0 ≤ max M_κ 0 * (C_frame * ‖b‖) from
        mul_nonneg (le_max_right _ _) (mul_nonneg hC_spec.1 (norm_nonneg _)))
      (fun z hz ↦ by
        unfold hilbertParameterSection
        rw [norm_smul, Real.norm_eq_abs]
        have hκ0 : |κ z| ≤ M_κ := by simpa only [Real.norm_eq_abs] using hMκ_spec z hz
        exact mul_le_mul (hκ0.trans (le_max_left _ _))
          ((hC_spec.2 b z).2 (hΩ hz)) (norm_nonneg _) (le_max_right _ _))
      (hmem b)
    calc ‖lin b‖
        ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * (max M_κ 0 * (C_frame * ‖b‖)) := hnorm
      _ = C_op * ‖b‖ := by dsimp only [C_op]; ring)

theorem hilbertParameterMap_ae_eq (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (b : Λ) :
    (hilbertParameterMap (p := p) hω F hΩ u frame hframe hκ b : ℂ → V) =ᵐ[volume.restrict Ω]
      hilbertParameterSection F u frame κ b := by
  simpa only [hilbertParameterMap, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk] using
    (hilbertParameterSection_memLp (p := p) hω F hΩ u frame hframe hκ b).coeFn_toLp

end ParameterMap

/-! ## Universal surjectivity bridge -/

section UniversalSurjectivity

variable {E H M V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Opens ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Any Fredholm state linearization `L` satisfying the weighted interior Cauchy–Riemann test
premise becomes universally surjective when paired with `hilbertParameterMap` for any
`AdmissibleContinuationFamily`, whenever `u` maps a nonempty open `W_u ⊆ sourceCore` into
`O_target`. -/
theorem surjective_universal_of_admissibleContinuationFamily
    (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    (b₀ : Λ)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (F.data b₀) lower upper input output)
    (L : X →L[ℝ] Lp V p (volume.restrict Ω)) (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hΩCore : closure sourceCore ⊆ (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u.map (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u.map (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {W_u : Set ℂ} (hW_open : IsOpen W_u) (hW_ne : W_u.Nonempty) (hW_sub : W_u ⊆ sourceCore)
    (hVisit : ∀ z ∈ W_u, stripMap u.map (ρ z) ∈ O_target) :
    Surjective (L.coprod (hilbertParameterMap (p := p) hω F hΩCore u.map frame hframe hκ)) := by
  let B := hilbertParameterMap (p := p) hω F hΩCore u.map frame hframe hκ
  have hW_Ω : W_u ⊆ (Ω : Set ℂ) := hW_sub.trans (subset_closure.trans hΩCore)
  apply surjective_continuationWeightedUniversal_of_hamiltonianDirections
    L B hL hΩ hJcr hScr hJsq hκ hκne hp hpt hq hqt htest hω u frame hframe hW_open hW_ne hW_Ω
  intro K hKc hKW
  -- Note `continuationHamiltonianDirection (F.data b₀) = continuationHamiltonianDirection D₀`.
  have hDirSame (K' : ContinuationHamiltonian I M) (w : R2) :
      continuationHamiltonianDirection (F.data b₀) u.map K' w =
        continuationHamiltonianDirection D₀ u.map K' w := by
    unfold continuationHamiltonianDirection
    rw [F.sameComplexStructure b₀]
  let g : ℂ → V := fun z ↦ κ z • frame z (continuationHamiltonianDirection D₀ u.map K (ρ z))
  have hg_cont : ContinuousOn g Ω :=
    hκ.smul (hframe _ (((continuous_continuationHamiltonianDirection hω D₀ u.map K
      u.continuous_stripMap).comp (ρ).continuous).continuousOn))
  have hg_zero : ∀ z, z ∉ closure sourceCore → g z = 0 := by
    intro z hz
    have hnot : ρ z ∉ ρ '' W_u := by
      rintro ⟨z', hz', heq⟩
      exact hz (subset_closure (hW_sub ((ρ).injective heq ▸ hz')))
    have hfun : (fun x : M ↦ K (ρ z, x)) = fun _ ↦ 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hKW h).1
    dsimp only [g]
    unfold continuationHamiltonianDirection
    rw [hfun, form.hamiltonianVectorField_const, Pi.zero_apply, map_zero, map_zero, smul_zero]
  obtain ⟨M_g, hMg⟩ := isCompact_closure_sourceCore.exists_bound_of_continuousOn (hg_cont.mono hΩCore)
  have hg_mem : MemLp g p (volume.restrict Ω) :=
    (memLp_and_eLpNorm_le_of_support_closure_sourceCore (p := p) hΩCore hg_cont hg_zero
      (le_max_right M_g 0)
      (fun z hz ↦ (hMg z hz).trans (le_max_left _ _))).1
  let y : Lp V p (volume.restrict Ω) := hg_mem.toLp g
  refine ⟨y, ?_, ?_⟩
  · -- Prove `y ∈ closure (range B)` using `F.dense_directions`.
    obtain ⟨b, hb⟩ := F.dense_directions hΩCore hW_open hW_sub u.map hVisit frame hframe K hKc hKW
    obtain ⟨C_frame, _, hC_zero⟩ := F.frame_direction_bound hΩCore u.map frame hframe
    obtain ⟨M_κ, hMκ⟩ := isCompact_closure_sourceCore.exists_bound_of_continuousOn (hκ.mono hΩCore)
    have htend : Tendsto (fun n ↦ B (b n)) atTop (𝓝 y) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let α : ℝ := (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * max M_κ 0 + 1
      have hα_pos : 0 < α := by
        dsimp only [α]
        have h1 : 0 ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ :=
          Real.rpow_nonneg ENNReal.toReal_nonneg _
        have h2 : 0 ≤ max M_κ 0 := le_max_right _ _
        linarith [mul_nonneg h1 h2]
      filter_upwards [hb (ε / α) (div_pos hε hα_pos)] with n hn
      rw [dist_eq_norm]
      let diff : ℂ → V := fun z ↦ hilbertParameterSection F u.map frame κ (b n) z - g z
      have hdiff_cont : ContinuousOn diff Ω :=
        (hilbertParameterSection_continuousOn hω F u.map frame hframe hκ (b n)).sub hg_cont
      have hdiff_zero : ∀ z, z ∉ closure sourceCore → diff z = 0 := by
        intro z hz
        dsimp only [diff, hilbertParameterSection]
        rw [(hC_zero (b n) z).1 hz, map_zero, smul_zero, hg_zero z hz, sub_zero]
      have hdiff_mem : MemLp diff p (volume.restrict Ω) :=
        (hilbertParameterSection_memLp (p := p) hω F hΩCore u.map frame hframe hκ (b n)).sub hg_mem
      have hEqLp : B (b n) - y = hdiff_mem.toLp diff := by
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_sub (B (b n)) y,
          hilbertParameterMap_ae_eq (p := p) hω F hΩCore u.map frame hframe hκ (b n),
          hg_mem.coeFn_toLp, hdiff_mem.coeFn_toLp] with z hsub hB hy hd
        rw [hsub, Pi.sub_apply, hB, hy, hd]
      rw [hEqLp]
      have hle := norm_toLp_le_of_support_closure_sourceCore (p := p) hΩCore hdiff_cont hdiff_zero
        (show 0 ≤ max M_κ 0 * (ε / α) from mul_nonneg (le_max_right _ _) (div_pos hε hα_pos).le)
        (fun z hz ↦ by
          dsimp only [diff, hilbertParameterSection, g]
          rw [← smul_sub, norm_smul, Real.norm_eq_abs]
          have hκz0 : |κ z| ≤ M_κ := by simpa only [Real.norm_eq_abs] using hMκ z hz
          have hκz : |κ z| ≤ max M_κ 0 := hκz0.trans (le_max_left _ _)
          exact mul_le_mul hκz (hn z (hΩCore hz)).le (norm_nonneg _) (le_max_right _ _))
        hdiff_mem
      have hpow_nn : 0 ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      calc ‖hdiff_mem.toLp diff‖
          ≤ (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * (max M_κ 0 * (ε / α)) := hle
        _ = ((volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * max M_κ 0) * (ε / α) := by ring
        _ < α * (ε / α) := by
            have hlt : (volume (closure sourceCore)).toReal ^ p.toReal⁻¹ * max M_κ 0 < α := by
              dsimp only [α]; linarith
            exact mul_lt_mul_of_pos_right hlt (div_pos hε hα_pos)
        _ = ε := mul_div_cancel₀ ε hα_pos.ne'
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨b n, rfl⟩)
  · filter_upwards [hg_mem.coeFn_toLp] with z hz
    rw [hz]
    dsimp only [g]
    rw [hDirSame]

/-- Specialization of `surjective_universal_of_admissibleContinuationFamily` to any
`CompactContinuationFamily` (automatically taking `W_u = sourceCore`). -/
theorem surjective_universal_compact {E_g : Type} [Fintype E_g]
    {P_minus P_plus : StripData (sphereProductForm (Dart E_g))}
    (K : CompactContinuationFamily P_minus P_plus) (b₀ : Λ)
    {lower upper : ChordInterval → Set (Dart E_g → UnitSphere)}
    {input output : C(ChordInterval, Dart E_g → UnitSphere)}
    (u : ContinuationStrip (K.family.data b₀) lower upper input output)
    (L : X →L[ℝ] Lp V p (volume.restrict Ω)) (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hΩCore : closure sourceCore ⊆ (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (frame : ∀ z : ℂ, TangentSpace (sphereProductModel (Dart E_g)) (stripMap u.map (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace (sphereProductModel (Dart E_g)) (stripMap u.map (ρ z)),
      ContinuousOn (fun z ↦
        (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle (sphereProductModel (Dart E_g))
          (Dart E_g → UnitSphere))) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω) :
    Surjective (L.coprod (hilbertParameterMap (p := p)
      (sphereProductForm_isSymplectic (Dart E_g)).isNondegenerate K.family hΩCore u.map frame hframe hκ)) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : Dart E_g, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  exact surjective_universal_of_admissibleContinuationFamily
    (sphereProductForm_isSymplectic (Dart E_g)).isNondegenerate K.family b₀ u L hL hΩ hΩCore
    hJcr hScr hJsq hκ hκne hp hpt hq hqt htest frame hframe
    isOpen_sourceCore sourceCore_nonempty subset_rfl (fun _ _ ↦ mem_univ _)

/-- Specialization of `surjective_universal_of_admissibleContinuationFamily` to any
`CylindricalContinuationFamily`, automatically discharging the free-region visit window `W_u` via
`K.free_region_visit`. -/
theorem surjective_universal_cylindrical {V_g E_g : Type} [Fintype V_g] [Fintype E_g] [DecidableEq E_g]
    {G : Graph V_g E_g} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E_g}
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E_g)) (Dart E_g → UnitSphere)}
    {hRef : (sphereProductForm (Dart E_g)).Compatible Jref}
    {upper : Finset E_g × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E_g))
      (Dart E_g → UnitSphere)}
    {hUpper : ∀ i, (sphereProductForm (Dart E_g)).Compatible (upper i)}
    {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {W : NativeCylindricalTestWindow hR} {s : Finset E_g} {a_cyl : Dart E_g → Vec3}
    {forward : Bool}
    (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward)
    (b₀ : Λ)
    {input : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data b₀)
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    (L : X →L[ℝ] Lp V p (volume.restrict Ω)) (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hΩCore : closure sourceCore ⊆ (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ ψ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (ψ : ℂ → V) z 1 + Jcr z (fderiv ℝ (ψ : ℂ → V) z Complex.I) + Scr z (ψ z)))
    (frame : ∀ z : ℂ,
      TangentSpace (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod
        (sphereProductModel (RemainingDart edge))) (stripMap u.map (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) →
      TangentSpace (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod
        (sphereProductModel (RemainingDart edge))) (stripMap u.map (ρ z)),
      ContinuousOn (fun z ↦
        (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle
          (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod
            (sphereProductModel (RemainingDart edge)))
          (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)))) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω) :
    Surjective (L.coprod (hilbertParameterMap (p := p)
      (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
        (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
      K.family hΩCore u.map frame hframe hκ)) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  have : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  have hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  have : ∀ _ : RemainingDart edge, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  obtain ⟨W_u, hW_open, hW_ne, hW_sub, hVisit⟩ := K.free_region_visit b₀ u
  exact surjective_universal_of_admissibleContinuationFamily
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
    K.family b₀ u L hL hΩ hΩCore hJcr hScr hJsq hκ hκne hp hpt hq hqt htest frame hframe
    hW_open hW_ne hW_sub hVisit

end UniversalSurjectivity

/-! ## Escaping end-window and uniform ball energy bridges -/

section EndWindowsAndEnergy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}

omit [FiniteDimensional ℝ E] in
/-- Escaping-end ordinary window equation and energy bound for ANY parameter `b : HilbertParameters`
(generalizing `eventually_cylindricalContinuationBetween_ordinary_window` across the entire
admissible family). -/
theorem escaping_end_window_of_admissible
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    {ι : Type} {l : Filter ι} (positive : Bool) (b : ι → Λ)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ∀ n : ι, ContinuationStrip (F.data (b n)) lower upper input output)
    (a : ι → ℝ) (ha : Tendsto a l (if positive then atTop else atBot))
    {K : Set R2} (hK : IsCompact K) {W : Set R2} (hW : MeasurableSet W)
    (hWK : W ⊆ K) (hWstrip : W ⊆ Floer.openStrip) :
    ∀ᶠ n in l,
      let End := if positive then P_plus else P_minus
      let v := compactStripShift (a n) (u n).map
      (∀ z ∈ W, mfderiv S I (stripMap v) z (1, 0) +
        End.complexStructure.tangentEndomorphism (z.2, stripMap v z)
          (stripTimeDerivative End v z) = 0) ∧
      (∫ z in W, stripDensity End v z) ≤ (u n).energy := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst : Continuous (Prod.fst : R2 → ℝ)).continuousOn
  cases positive with
  | false =>
    change Tendsto a l atBot at ha
    filter_upwards [ha.eventually (eventually_le_atBot (-B))] with n hn
    have hWA : ∀ z ∈ W, z.1 + a n ∈ Iic (0 : ℝ) := by
      intro z hz
      have hh := (le_abs_self z.1).trans (by simpa only [Real.norm_eq_abs] using hB z (hWK hz))
      change z.1 + a n ≤ 0
      linarith
    exact ⟨fun z hz ↦ (u n).compactStripShift_equation_onEnd
        (F.exact_negative (b n)) (a n) z (hWstrip hz) (hWA z hz),
      (u n).compactStripShift_integral_density_le_energy
        (F.exact_negative (b n)) (a n) hW hWstrip hWA⟩
  | true =>
    change Tendsto a l atTop at ha
    filter_upwards [ha.eventually (eventually_ge_atTop (1 + B))] with n hn
    have hWA : ∀ z ∈ W, z.1 + a n ∈ Ici (1 : ℝ) := by
      intro z hz
      have hh := (neg_abs_le z.1).trans'
        (neg_le_neg (by simpa only [Real.norm_eq_abs] using hB z (hWK hz)))
      change 1 ≤ z.1 + a n
      linarith
    exact ⟨fun z hz ↦ (u n).compactStripShift_equation_onEnd
        (F.exact_positive (b n)) (a n) z (hWstrip hz) (hWA z hz),
      (u n).compactStripShift_integral_density_le_energy
        (F.exact_positive (b n)) (a n) hW hWstrip hWA⟩

/-- Uniform curvature and area-to-energy allowance across EVERY parameter `b` in the closed ball
`closedBall (0 : HilbertParameters) R_ball` and every compact target subset `C`. -/
theorem uniform_energy_bound_on_ball_of_admissible
    (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)
    {C : Set M} (hC : IsCompact C) {R_ball : ℝ} (hR_ball : 0 ≤ R_ball) :
    ∃ B_unif : ℝ, 0 ≤ B_unif ∧ ∀ b ∈ closedBall (0 : Λ) R_ball,
      ∀ {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
        (u : ContinuationStrip (F.data b) lower upper input output),
      (∀ z ∈ Floer.openStrip, stripMap u.map z ∈ C) →
      ∀ {a_seq b_seq c_seq d_seq : ℕ → ℝ},
        Tendsto a_seq atTop atBot → Tendsto b_seq atTop atTop →
        Tendsto c_seq atTop (𝓝 0) → Tendsto d_seq atTop (𝓝 1) →
        (∀ n, a_seq n ≤ b_seq n) → (∀ n, 0 < c_seq n) →
        (∀ n, c_seq n ≤ d_seq n) → (∀ n, d_seq n < 1) →
        ∀ {A : ℝ}, Tendsto (fun n ↦ ∫ z in Icc (a_seq n, c_seq n) (b_seq n, d_seq n),
          continuationAreaDensity (form := form) u.map z) atTop (𝓝 A) →
        0 ≤ u.energy ∧
          u.energy ≤ A +
            continuationEndIntegral (fun t x ↦ P_plus.hamiltonian (t, x)) input -
            continuationEndIntegral (fun t x ↦ P_minus.hamiltonian (t, x)) output + B_unif := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hCurv⟩ := F.curvature_bound hC
  refine ⟨B₀ + B₁ * R_ball, by positivity,
    fun b hb lower upper input output u hu a_seq b_seq c_seq d_seq ha hb_s hc hd hab hcpos hcd hdlt A hA ↦ ?_⟩
  have hb_norm : ‖b‖ ≤ R_ball := by simpa only [mem_closedBall_zero_iff] using hb
  have hCost : (∫ z in Floer.openStrip, |(F.data b).curvature z (stripMap u.map z)|) ≤
      B₀ + B₁ * R_ball :=
    (hCurv b (stripMap u.map) u.continuous_stripMap hu).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb_norm hB₁))
  refine ⟨u.energy_nonneg, ?_⟩
  rw [u.energy_eq_of_area_limit hω (F.cylindricalEnds b)
    P_minus.hamiltonian.contMDiff.continuous P_plus.hamiltonian.contMDiff.continuous
    ha hb_s hc hd hab hcpos hcd hdlt hA]
  have hnorm := abs_integral_le_integral_abs (f := fun z ↦ (F.data b).curvature z (stripMap u.map z))
    (μ := (volume : Measure R2).restrict Floer.openStrip)
  linarith [neg_le_abs (∫ z in Floer.openStrip, (F.data b).curvature z (stripMap u.map z))]

end EndWindowsAndEnergy

end JainFirst.Unconditional.ContinuationData
