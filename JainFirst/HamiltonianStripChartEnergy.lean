module

public import JainFirst.StripChartUniformCoercivity
public import JainFirst.ChordFlowConcentrationDensity
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.StableExtraction3Source
import all JainFirst.Floer.Strip

/-!
# Chart (L^2) control by the original area of a Hamiltonian neck

An actual compact straightened chart controls both coordinate derivatives
by the physical Floer density. The constant is joint in time and the
compact target region, independent of the neck length or position.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "T" => Icc (0 : ℝ) 1
local notation "Tᵒ" => Ioo (0 : ℝ) 1
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} (P : StripData form)
  {L₀ L₁ : Set M}

local notation "Iᵥ" => 𝓘(ℝ, V)

omit [FiniteDimensional ℝ V] in
private theorem stripChart_norm_le_basis (A : (ℝ × ℝ) →L[ℝ] V) :
    ‖A‖ ≤ ‖A (1, 0)‖ + ‖A (0, 1)‖ := by
  apply A.opNorm_le_bound (by positivity)
  intro q
  have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
  calc
    ‖A q‖ = ‖q.1 • A (1, 0) + q.2 • A (0, 1)‖ := by
      conv_lhs => rw [hq, map_add, map_smul, map_smul]
    _ ≤ ‖q.1‖ * ‖A (1, 0)‖ + ‖q.2‖ * ‖A (0, 1)‖ := by
      simpa only [norm_smul] using norm_add_le (q.1 • A (1, 0)) (q.2 • A (0, 1))
    _ ≤ (‖A (1, 0)‖ + ‖A (0, 1)‖) * ‖q‖ := by
      rw [add_mul, mul_comm ‖A (1, 0)‖, mul_comm ‖A (0, 1)‖]
      exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le q) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le q) (norm_nonneg _))

private theorem stripChart_rect_restrict (a b : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ T) =
      volume.restrict (Ioo a b ×ˢ Tᵒ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Ioo_eq_restrict_Icc, restrict_Ioo_eq_restrict_Icc]

/-- On any neck rectangle contained in a compact actual straightened chart
region, squared coordinate derivative is integrable and its integral is
bounded by a common multiple of that neck's original Floer energy. -/
theorem exists_hamiltonianStrip_chart_energySq_le
    (hω : form.IsSymplectic) (ψ : PartialDiffeomorph I Iᵥ M V ∞)
    {K : Set V} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ C > 0, ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : Strip P input output) (a b : ℝ),
      let Q := Icc a b ×ˢ T
      let v := stripMap (chordFlowStraightenedStrip hω u).map
      let w := ψ ∘ v
      MapsTo v Q ψ.source → MapsTo w Q K →
      IntegrableOn (fun z ↦ ‖fderivWithin ℝ w Q z‖ ^ 2) Q ∧
        (∫ z in Q, ‖fderivWithin ℝ w Q z‖ ^ 2) ≤ C * ∫ z in Q, stripDensity P u.map z := by
  let D := chordFlowStraightenedData P hω
  let J := chordEndChartStructure D.complexStructure ψ
  obtain ⟨c, hc, hCoercive⟩ := exists_stripChart_uniform_taming D ψ hK hKψ
  have hJ : ContinuousOn J (T ×ˢ K) :=
    (continuousOn_chordEndChartStructure D.complexStructure ψ).mono
      (prod_mono (subset_univ _) hKψ)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hJ
  let b₀ := max B 0
  let C := (1 + b₀) ^ 2 / c
  have hC : 0 < C := div_pos (sq_pos_of_pos (by dsimp [b₀]; positivity)) hc
  refine ⟨C, hC, ?_⟩
  intro input output u a b
  let Q := Icc a b ×ˢ T
  let Qopen := Ioo a b ×ˢ Tᵒ
  let u' := chordFlowStraightenedStrip hω u
  let v := stripMap u'.map
  let w := ψ ∘ v
  let d := fderivWithin ℝ w Q
  change MapsTo v Q ψ.source → MapsTo w Q K → _
  intro hmap hKmap
  have hSub : Qopen ⊆ Q := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hClosed : Q ⊆ closedStrip := fun _ hz ↦ hz.2
  have hOpen : IsOpen Qopen := isOpen_Ioo.prod isOpen_Ioo
  have hSmooth : ContDiffOn ℝ ∞ w Q :=
    (ψ.contMDiffOn.comp (u'.smooth.mono hClosed) hmap).contDiffOn
  have hD (z : ℝ × ℝ) (hz : z ∈ Qopen) (p : ℝ × ℝ) :
      d z p = mfderiv I Iᵥ ψ (v z) (mfderiv IR I v z p) := by
    have hq := hOpen.mem_nhds hz
    have hx : closedStrip ∈ 𝓝 z := mem_of_superset hq (hSub.trans hClosed)
    have hd := (u'.smooth.mdifferentiableOn (by simp)).mdifferentiableAt hx
    have hp := ψ.mdifferentiableAt (by simp) (hmap (hSub hz))
    have he := mfderiv_comp z hp hd
    rw [mfderiv_eq_fderiv] at he
    change fderivWithin ℝ w Q z p = _
    rw [fderivWithin_of_mem_nhds (mem_of_superset hq hSub)]
    exact DFunLike.congr_fun he p
  have hPoint (z : ℝ × ℝ) (hz : z ∈ Qopen) :
      ‖d z‖ ^ 2 ≤ C * stripDensity P u.map z := by
    let A := d z
    let s := A (1, 0)
    let t := A (0, 1)
    have hCR : t = J (z.2, w z) s := by
      have h := u'.timeDerivative_eq_complexStructure (z := z) hz.2
      rw [chordFlowStraightenedData_timeDerivative] at h
      change mfderiv IR I v z (0, 1) = D.complexStructure.tangentEndomorphism
        (z.2, v z) (mfderiv IR I v z (1, 0)) at h
      change d z (0, 1) = J (z.2, w z) (d z (1, 0))
      rw [hD z hz (0, 1), hD z hz (1, 0), h]
      exact (chordEndChartStructure_mfderiv D.complexStructure ψ z.2
        (hmap (hSub hz)) _).symm
    have hArea : boundaryChartForm form ψ (w z) ![s, t] = stripDensity P u.map z := by
      change boundaryChartForm form ψ (ψ (v z)) ![d z (1, 0), d z (0, 1)] = _
      rw [hD z hz (1, 0), hD z hz (0, 1), boundaryChartForm_apply_mfderiv form ψ (hmap (hSub hz))]
      exact chordFlowStraightenedMap_density P hω u hz.2
    have htame := hCoercive z.2 (hSub hz).2 (w z) (hKmap (hSub hz)) s
    rw [← hCR, hArea] at htame
    have hBt : ‖J (z.2, w z)‖ ≤ b₀ := (hB _ ⟨(hSub hz).2, hKmap (hSub hz)⟩).trans
      (le_max_left _ _)
    have hOp : ‖A‖ ≤ (1 + b₀) * ‖s‖ := by
      refine (stripChart_norm_le_basis A).trans ?_
      rw [show A (0, 1) = J (z.2, w z) s from hCR, add_mul, one_mul]
      exact add_le_add le_rfl ((J (z.2, w z)).le_of_opNorm_le hBt s)
    change ‖A‖ ^ 2 ≤ C * stripDensity P u.map z
    calc
      _ ≤ ((1 + b₀) * ‖s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hOp 2
      _ = (1 + b₀) ^ 2 * ‖s‖ ^ 2 := mul_pow _ _ _
      _ ≤ (1 + b₀) ^ 2 * (stripDensity P u.map z / c) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).2 (by simpa only [mul_comm] using htame)) (sq_nonneg _)
      _ = _ := by dsimp [C]; ring
  have hContinuous : ContinuousOn (fun z ↦ ‖d z‖ ^ 2) Qopen := by
    apply (((hSmooth.mono hSub).continuousOn_fderivWithin
      hOpen.uniqueDiffOn (by simp)).norm.pow 2).congr
    intro z hz
    change ‖fderivWithin ℝ w Q z‖ ^ 2 = ‖fderivWithin ℝ w Qopen z‖ ^ 2
    rw [fderivWithin_of_mem_nhds (hOpen.mem_nhds hz),
      fderivWithin_of_mem_nhds (mem_of_superset (hOpen.mem_nhds hz) hSub)]
  have hDom : ∀ᵐ z ∂volume.restrict Qopen, ‖d z‖ ^ 2 ≤ C * stripDensity P u.map z :=
    ae_restrict_of_forall_mem hOpen.measurableSet hPoint
  have hE : IntegrableOn (stripDensity P u.map) Qopen := u.finiteEnergy.mono_set (fun _ hz ↦ hz.2)
  have hI : IntegrableOn (fun z ↦ ‖d z‖ ^ 2) Qopen := by
    apply (hE.const_mul C).mono' (hContinuous.aestronglyMeasurable hOpen.measurableSet)
    filter_upwards [hDom] with z hz
    simpa only [Real.norm_of_nonneg (sq_nonneg ‖d z‖)] using hz
  have hInt : (∫ z in Qopen, ‖d z‖ ^ 2) ≤ C * ∫ z in Qopen, stripDensity P u.map z := by
    rw [← integral_const_mul]
    exact integral_mono_ae hI (hE.const_mul C) hDom
  have hμ : (volume : Measure (ℝ × ℝ)).restrict Q = volume.restrict Qopen :=
    stripChart_rect_restrict a b
  change Integrable (fun z ↦ ‖d z‖ ^ 2) (volume.restrict Q) ∧
    (∫ z in Q, ‖d z‖ ^ 2) ≤ C * ∫ z in Q, stripDensity P u.map z
  rw [hμ]
  exact ⟨hI, hInt⟩

end JainFirst.Floer.V4
