module

public import JainFirst.Pairwise.NativeRelativeContinuationTranslatedDensity
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalDirections
public import JainFirst.StripComplexRealization
import all JainFirst.StripComplexRealization

/-!
# Translated relative Hamiltonian directions in the actual weighted target

The original two translated Hilbert families already approximate every local
Hamiltonian direction uniformly.  At a fixed positive neck their source
supports lie in one compact union of rectangles.  Multiplication by the
original continuous weight therefore gives convergence in the actual Lp
target and membership in the closure of the actual relative-parameter range.

The original physical map and frame are retained.  No translated map is
asserted to solve a comparison equation, no disjointness of the windows is
needed, and no new perturbation family or operator is selected.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal

open JainFirst.Analysis JainFirst.Floer JainFirst.UREG
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM
local notation "Ω" => openComplexStrip
local notation "ν" => (volume.restrict (Ω : Set ℂ) : Measure ℂ)

/-- Both closed original source cores after the literal neck translations. -/
def translatedDirectionSupport (T : ℝ) : Set ℂ :=
  (fun z : ℂ ↦ z + (T : ℂ)) ⁻¹' closure sourceCore ∪
    (fun z : ℂ ↦ z - (T : ℂ)) ⁻¹' closure sourceCore

theorem isCompact_translatedDirectionSupport (T : ℝ) :
    IsCompact (translatedDirectionSupport T) := by
  apply IsCompact.union
  · exact (Homeomorph.addRight (T : ℂ)).isCompact_preimage.mpr isCompact_closure_sourceCore
  · simpa only [Homeomorph.coe_addRight, sub_eq_add_neg] using
      (Homeomorph.addRight (-(T : ℂ))).isCompact_preimage.mpr isCompact_closure_sourceCore

theorem translatedDirectionSupport_subset_strip (T : ℝ) :
    translatedDirectionSupport T ⊆ (Ω : Set ℂ) := by
  intro z hz
  change z.im ∈ Ioo (0 : ℝ) 1
  rcases hz with hz | hz
  · have h := (closure_sourceCore_subset_band hz).2
    simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using h
  · have h := (closure_sourceCore_subset_band hz).2
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h

theorem mem_translatedDirectionSupport_of_core (T : ℝ) (left : Bool) {z : ℂ}
    (hz : (if left then z + (T : ℂ) else z - (T : ℂ)) ∈ sourceCore) :
    z ∈ translatedDirectionSupport T := by
  cases left
  · exact Or.inr (subset_closure hz)
  · exact Or.inl (subset_closure hz)

section CompactLp

variable {V : Type} [NormedAddCommGroup V] {p : ℝ≥0∞}

private theorem memLp_and_eLpNorm_le_on_compact
    {C : Set ℂ} (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set ℂ))
    {f : ℂ → V} (hf : ContinuousOn f Ω)
    (hzero : ∀ z, z ∉ C → f z = 0)
    {M : ℝ} (hbound : ∀ z ∈ C, ‖f z‖ ≤ M) :
    MemLp f p ν ∧ eLpNorm f p ν ≤
      (volume C) ^ p.toReal⁻¹ * ENNReal.ofReal M := by
  have hCm : MeasurableSet C := hC.measurableSet
  have hind : f = C.indicator f := by
    funext z
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz, hzero z hz]
  have heq : eLpNorm f p ν = eLpNorm f p (volume.restrict C) := by
    conv_lhs => rw [hind]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hCm.nullMeasurableSet,
      Measure.restrict_restrict_of_subset hCΩ]
  have hle : eLpNorm f p ν ≤ (volume C) ^ p.toReal⁻¹ * ENNReal.ofReal M := by
    rw [heq]
    have h := eLpNorm_le_of_ae_bound (μ := volume.restrict C) (p := p)
      (C := M) ((hf.mono hCΩ).aestronglyMeasurable hCm)
      (ae_restrict_of_forall_mem hCm fun z hz ↦ hbound z hz)
    simpa only [Measure.restrict_apply_univ, mul_comm] using h
  have hvol : volume C < ⊤ := hC.measure_lt_top
  have hfin : eLpNorm f p ν < ⊤ := by
    refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hvol.ne
  exact ⟨hfin, hle⟩

private theorem norm_toLp_le_on_compact
    {C : Set ℂ} (hC : IsCompact C) (hCΩ : C ⊆ (Ω : Set ℂ))
    {f : ℂ → V} (hf : ContinuousOn f Ω)
    (hzero : ∀ z, z ∉ C → f z = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ∈ C, ‖f z‖ ≤ M)
    (hmem : MemLp f p ν) :
    ‖hmem.toLp f‖ ≤ (volume C).toReal ^ p.toReal⁻¹ * M := by
  have hle := (memLp_and_eLpNorm_le_on_compact (p := p) hC hCΩ hf hzero hbound).2
  have hvol : volume C < ⊤ := hC.measure_lt_top
  have hpow : (volume C) ^ p.toReal⁻¹ ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hvol.ne).ne
  have hprod : (volume C) ^ p.toReal⁻¹ * ENNReal.ofReal M ≠ ⊤ :=
    ENNReal.mul_ne_top hpow ENNReal.ofReal_ne_top
  rw [Lp.norm_toLp]
  calc (eLpNorm f p ν).toReal
      ≤ ((volume C) ^ p.toReal⁻¹ * ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono hprod hle
    _ = (volume C).toReal ^ p.toReal⁻¹ * M := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM]

end CompactLp

section Directions

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {A : StripData form} {O Ktarget : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O Ktarget)

omit [FiniteDimensional ℝ E] in
private theorem shiftedPerturbation_fibre_eq_zero
    (F : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O Ktarget)
    (b : Λ) (a : ℝ) (z : ℂ) (hz : z + (a : ℂ) ∉ closure sourceCore) :
    (fun x : M ↦ shiftHamiltonian (F.perturbation b) a (ρ z, x)) = fun _ ↦ 0 := by
  funext x
  change F.perturbation b (((ρ z).1 + a, (ρ z).2), x) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro h
  obtain ⟨w, hw, heq⟩ := (F.tsupport_perturbation_subset b h).1
  have hwz : w = z + (a : ℂ) :=
    (ρ).injective (heq.trans (realProd_add_real a z).symm)
  exact hz (hwz ▸ hw)

omit [FiniteDimensional ℝ E] in
/-- The actual effective relative direction vanishes outside the same
compact union of translated source cores, independently of target support. -/
theorem effectiveDirection_eq_zero_off_support
    (D : ContinuationData form) (u : C(Square, M))
    (T : ℝ) (c : Λ × Λ) (z : ℂ) (hz : z ∉ translatedDirectionSupport T) :
    continuationHamiltonianDirection D u
      (effectiveTranslatedPerturbation Kplus Kminus T c) (ρ z) = 0 := by
  have hp : z + (T : ℂ) ∉ closure sourceCore := fun h ↦ hz (Or.inl h)
  have hm : z + ((-T : ℝ) : ℂ) ∉ closure sourceCore := by
    simpa only [Complex.ofReal_neg, ← sub_eq_add_neg] using
      (show z - (T : ℂ) ∉ closure sourceCore from fun h ↦ hz (Or.inr h))
  have hpz : continuationHamiltonianDirection D u
      (shiftHamiltonian (Kplus.perturbation c.1) T) (ρ z) = 0 := by
    unfold continuationHamiltonianDirection
    rw [shiftedPerturbation_fibre_eq_zero Kplus c.1 T z hp,
      form.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  have hmz : continuationHamiltonianDirection D u
      (shiftHamiltonian (Kminus.perturbation c.2) (-T)) (ρ z) = 0 := by
    unfold continuationHamiltonianDirection
    rw [shiftedPerturbation_fibre_eq_zero Kminus c.2 (-T) z hm,
      form.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  rw [effectiveTranslatedPerturbation_direction, translatedPerturbation_direction_split,
    hpz, hmz, add_zero, smul_zero, smul_zero]

/-- Every localized physical Hamiltonian test on either visited translated
core belongs to the closure of the actual relative-parameter range.  The
premise on B is its literal physical readout, not a surjectivity assumption. -/
theorem exists_effectiveHamiltonianDirection_mem_closure_range
    (hω : form.IsNondegenerate) (D : ContinuationData form)
    {T : ℝ} (hT : 0 < T) (left : Bool)
    (u : C(Square, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (B : (Λ × Λ) →L[ℝ] Lp V p ν)
    (hB : ∀ c : Λ × Λ, B c =ᵐ[ν] fun z ↦
      κ z • frame z (continuationHamiltonianDirection D u
        (effectiveTranslatedPerturbation Kplus Kminus T c) (ρ z)))
    {W : Set ℂ} (hW : IsOpen W)
    (hWcore : ∀ z ∈ W, (if left then z + (T : ℂ) else z - (T : ℂ)) ∈ sourceCore)
    (hVisit : ∀ z ∈ W, stripMap u (ρ z) ∈ O)
    (K : ContinuationHamiltonian I M)
    (hKc : HasCompactSupport (K : Point × M → ℝ))
    (hKW : tsupport (K : Point × M → ℝ) ⊆ (ρ '' W) ×ˢ univ) :
    ∃ y : Lp V p ν, y ∈ closure (range B) ∧
      y =ᵐ[ν] fun z ↦ κ z • frame z (continuationHamiltonianDirection D u K (ρ z)) := by
  let C := translatedDirectionSupport T
  have hC : IsCompact C := isCompact_translatedDirectionSupport T
  have hCΩ : C ⊆ (Ω : Set ℂ) := translatedDirectionSupport_subset_strip T
  have hu : Continuous (stripMap u) := u.continuous.comp
    ((continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  let param (c : Λ × Λ) (z : ℂ) : V := κ z • frame z
    (continuationHamiltonianDirection D u (effectiveTranslatedPerturbation Kplus Kminus T c) (ρ z))
  let g (z : ℂ) : V := κ z • frame z (continuationHamiltonianDirection D u K (ρ z))
  have hparam_cont (c : Λ × Λ) : ContinuousOn (param c) Ω :=
    hκ.smul (hframe _ (((continuous_continuationHamiltonianDirection hω D u
      (effectiveTranslatedPerturbation Kplus Kminus T c) hu).comp (ρ).continuous).continuousOn))
  have hg_cont : ContinuousOn g Ω :=
    hκ.smul (hframe _ (((continuous_continuationHamiltonianDirection hω D u K hu).comp
      (ρ).continuous).continuousOn))
  have hg_zero : ∀ z, z ∉ C → g z = 0 := by
    intro z hz
    have hnot : ρ z ∉ ρ '' W := by
      rintro ⟨z', hz', heq⟩
      have hzw : z ∈ W := (ρ).injective heq ▸ hz'
      exact hz (mem_translatedDirectionSupport_of_core T left (hWcore z hzw))
    have hfun : (fun x : M ↦ K (ρ z, x)) = fun _ ↦ 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hKW h).1
    dsimp only [g]
    unfold continuationHamiltonianDirection
    rw [hfun, form.hamiltonianVectorField_const, Pi.zero_apply, map_zero, map_zero, smul_zero]
  obtain ⟨Mg, hMg⟩ := hC.exists_bound_of_continuousOn (hg_cont.mono hCΩ)
  have hg_mem : MemLp g p ν :=
    (memLp_and_eLpNorm_le_on_compact hC hCΩ hg_cont hg_zero hMg).1
  let y : Lp V p ν := hg_mem.toLp g
  refine ⟨y, ?_, hg_mem.coeFn_toLp⟩
  have hΩleft : ∀ z ∈ closure sourceCore, z - (T : ℂ) ∈ (Ω : Set ℂ) := by
    intro z hz
    have h := (closure_sourceCore_subset_band hz).2
    change (z - (T : ℂ)).im ∈ Ioo (0 : ℝ) 1
    simpa using h
  have hΩright : ∀ z ∈ closure sourceCore, z + (T : ℂ) ∈ (Ω : Set ℂ) := by
    intro z hz
    have h := (closure_sourceCore_subset_band hz).2
    change (z + (T : ℂ)).im ∈ Ioo (0 : ℝ) 1
    simpa using h
  obtain ⟨c, hc⟩ := effectiveTranslatedPerturbation_dense_directions Kplus Kminus D hT left
    hΩleft hΩright hW hWcore u hVisit frame hframe K hKc hKW
  obtain ⟨Mκ, hMκ⟩ := hC.exists_bound_of_continuousOn (hκ.mono hCΩ)
  have htend : Tendsto (fun n ↦ B (c n)) atTop (𝓝 y) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let α : ℝ := (volume C).toReal ^ p.toReal⁻¹ * max Mκ 0 + 1
    have hα : 0 < α := by
      dsimp only [α]
      have hpow : 0 ≤ (volume C).toReal ^ p.toReal⁻¹ :=
        Real.rpow_nonneg ENNReal.toReal_nonneg _
      linarith [mul_nonneg hpow (le_max_right Mκ 0)]
    filter_upwards [hc (ε / α) (div_pos hε hα)] with n hn
    rw [dist_eq_norm]
    let diff (z : ℂ) := param (c n) z - g z
    have hdiff_cont : ContinuousOn diff Ω := (hparam_cont (c n)).sub hg_cont
    have hdiff_zero : ∀ z, z ∉ C → diff z = 0 := by
      intro z hz
      dsimp only [diff, param]
      rw [effectiveDirection_eq_zero_off_support Kplus Kminus D u T (c n) z hz,
        map_zero, smul_zero, hg_zero z hz, sub_zero]
    have hparam_mem : MemLp (param (c n)) p ν :=
      (memLp_congr_ae (hB (c n))).1 (Lp.memLp (B (c n)))
    have hdiff_mem : MemLp diff p ν := hparam_mem.sub hg_mem
    have hEq : B (c n) - y = hdiff_mem.toLp diff := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_sub (B (c n)) y, hB (c n), hg_mem.coeFn_toLp,
        hdiff_mem.coeFn_toLp] with z hsub hBz hy hd
      rw [hsub, Pi.sub_apply, hBz, hy, hd]
    rw [hEq]
    have hle := norm_toLp_le_on_compact hC hCΩ hdiff_cont hdiff_zero
      (show 0 ≤ max Mκ 0 * (ε / α) from
        mul_nonneg (le_max_right _ _) (div_pos hε hα).le)
      (fun z hz ↦ by
        dsimp only [diff, param, g]
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        have hκz : |κ z| ≤ max Mκ 0 :=
          (show |κ z| ≤ Mκ by simpa only [Real.norm_eq_abs] using hMκ z hz).trans (le_max_left _ _)
        exact mul_le_mul hκz (hn z (hCΩ hz)).le (norm_nonneg _) (le_max_right _ _))
      hdiff_mem
    calc ‖hdiff_mem.toLp diff‖
        ≤ (volume C).toReal ^ p.toReal⁻¹ * (max Mκ 0 * (ε / α)) := hle
      _ = ((volume C).toReal ^ p.toReal⁻¹ * max Mκ 0) * (ε / α) := by ring
      _ < α * (ε / α) := by
        apply mul_lt_mul_of_pos_right _ (div_pos hε hα)
        dsimp only [α]
        linarith
      _ = ε := mul_div_cancel₀ ε hα.ne'
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨c n, rfl⟩)

end Directions

end JainFirst.Pairwise.NativeRelativeContinuationUniversal
