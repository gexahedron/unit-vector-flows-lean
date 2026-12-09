module

public import JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula
public import JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput

/-! The positive sewing parameter gives the actual normalized second chart. -/

open Filter Function Set Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

/-- The actual second-input dilation extends through the zero parameter. -/
def secondInputSewingDilation (u : SewingParameters 1 0) : ℝ :=
  secondInputDilationLinear (secondInputSewingRadius u)

theorem secondInputSewingDilation_eq (u : SewingParameters 1 0) (hu : SewingPositive u) :
    secondInputSewingDilation u = secondInputDilation (secondInputSewingRadius u)
      (secondInputSewingRadius_pos u hu) :=
  (secondInputDilation_eq_linear _ _).symm

theorem secondInputSewingDilation_pos (u : SewingParameters 1 0) (hu : SewingPositive u) :
    0 < secondInputSewingDilation u := by
  rw [secondInputSewingDilation_eq u hu]
  exact secondInputDilation_pos _ _

theorem secondInputSewingDilation_zero {u : SewingParameters 1 0} (hu : SewingNodal u) :
    secondInputSewingDilation u = 0 := by
  unfold secondInputSewingDilation secondInputDilationLinear
  simp only [secondInputSewingRadius_zero hu, mul_zero, zero_div]

theorem contDiff_secondInputSewingDilation : ContDiff ℝ ∞ secondInputSewingDilation := by
  unfold secondInputSewingDilation secondInputDilationLinear
  exact (contDiff_const.mul secondInputSewingRadius_contDiff).div_const _

private def sewingWeight : ℝ := 16 * (1 + oneNodeCayleyGap)

private theorem sewingWeight_pos : 0 < sewingWeight := by
  unfold sewingWeight
  positivity [oneNodeCayleyGap_pos]

private theorem secondDilation_eq_exp (u : SewingParameters 1 0) :
    secondInputSewingDilation u = (1 - Real.exp (-(parameter u))) / sewingWeight := by
  unfold secondInputSewingDilation secondInputDilationLinear secondInputSewingRadius
    sewingWeight oneNodeScale parameter
  have hn : (1 : ℝ) + oneNodeCayleyGap ≠ 0 := by positivity [oneNodeCayleyGap_pos]
  field_simp
  ring

private theorem secondDilation_lt (u : SewingParameters 1 0) :
    secondInputSewingDilation u < 1 / sewingWeight := by
  rw [secondDilation_eq_exp]
  exact div_lt_div_of_pos_right (sub_lt_self _ (Real.exp_pos _)) sewingWeight_pos

private def normalizedScale (u : SewingParameters 1 0) : ℝ :=
  secondInputSewingDilation u / (1 + secondInputSewingDilation u)

private def maxNormalizedScale : ℝ := 1 / (1 + sewingWeight)

private theorem maxNormalizedScale_lt_quarter : maxNormalizedScale < 1 / 4 := by
  have hn : 0 < (1 : ℝ) + sewingWeight := by positivity [sewingWeight_pos]
  apply (div_lt_div_iff₀ hn (by norm_num : (0 : ℝ) < 4)).2
  unfold sewingWeight
  linarith [oneNodeCayleyGap_pos]

private theorem normalizedScale_pos (u : SewingParameters 1 0) (hu : SewingPositive u) :
    0 < normalizedScale u :=
  div_pos (secondInputSewingDilation_pos u hu) (by positivity [secondInputSewingDilation_pos u hu])

private theorem normalizedScale_lt (u : SewingParameters 1 0) (hu : SewingPositive u) :
    normalizedScale u < maxNormalizedScale := by
  apply (div_lt_div_iff₀ (by positivity [secondInputSewingDilation_pos u hu])
    (by positivity [sewingWeight_pos])).2
  have h := (lt_div_iff₀ sewingWeight_pos).1 (secondDilation_lt u)
  nlinarith only [h]

private def fromNormalizedScale (q : ℝ) : ℝ := q / (1 - q)

private theorem inverseDilation_pos {q : ℝ} (hq : q ∈ Ioo 0 maxNormalizedScale) :
    0 < fromNormalizedScale q :=
  div_pos hq.1 (by linarith [hq.2, maxNormalizedScale_lt_quarter])

private theorem inverseDilation_lt {q : ℝ} (hq : q ∈ Ioo 0 maxNormalizedScale) :
    fromNormalizedScale q < 1 / sewingWeight := by
  apply (div_lt_div_iff₀ (by linarith [hq.2, maxNormalizedScale_lt_quarter]) sewingWeight_pos).2
  have h := (lt_div_iff₀ (by positivity [sewingWeight_pos])).1 hq.2
  nlinarith only [h]

private theorem inverseDilation_normalizedScale (u : SewingParameters 1 0) (hu : SewingPositive u) :
    fromNormalizedScale (normalizedScale u) = secondInputSewingDilation u := by
  have hn : (1 : ℝ) - normalizedScale u ≠ 0 := by
    have h := normalizedScale_lt u hu
    linarith [maxNormalizedScale_lt_quarter]
  apply (div_eq_iff hn).2
  unfold normalizedScale
  have hs : (1 : ℝ) + secondInputSewingDilation u ≠ 0 := by
    positivity [secondInputSewingDilation_pos u hu]
  field_simp
  ring

private theorem normalizedScale_inverseDilation {q : ℝ} (hq : q ∈ Ioo 0 maxNormalizedScale) :
    fromNormalizedScale q / (1 + fromNormalizedScale q) = q := by
  have hn : 1 + fromNormalizedScale q ≠ 0 := by positivity [inverseDilation_pos hq]
  apply (div_eq_iff hn).2
  unfold fromNormalizedScale
  have hq' : (1 : ℝ) - q ≠ 0 := by linarith [hq.2, maxNormalizedScale_lt_quarter]
  field_simp
  ring

private def positiveSource : Set (SewingParameters 1 0) := {u | SewingPositive u}

private def reparamTarget : Set (SewingParameters 1 0) :=
  {u | SewingPositive u ∧ scaleAt u < maxNormalizedScale}

private def reparam (u : SewingParameters 1 0) : SewingParameters 1 0 :=
  oneNodeParameter (secondInputReflectedParameter (normalizedScale u))

private def reparamInverse (u : SewingParameters 1 0) : SewingParameters 1 0 :=
  oneNodeParameter (-Real.log (1 - sewingWeight * fromNormalizedScale (scaleAt u)))

private theorem reparam_scale (u : SewingParameters 1 0) (hu : SewingPositive u) :
    scaleAt (reparam u) = normalizedScale u := by
  rw [reparam, scaleAt, parameter_oneNodeParameter]
  exact oneNodeScale_reflectedParameter ((normalizedScale_lt u hu).trans maxNormalizedScale_lt_quarter)

private theorem reparam_mem (u : SewingParameters 1 0) (hu : SewingPositive u) :
    reparam u ∈ reparamTarget := by
  refine ⟨?_, ?_⟩
  · apply (sewingPositive_iff_parameter _).mpr
    rw [reparam, parameter_oneNodeParameter]
    exact reflectedParameter_pos (normalizedScale_pos u hu)
      ((normalizedScale_lt u hu).trans maxNormalizedScale_lt_quarter)
  · rw [reparam_scale u hu]
    exact normalizedScale_lt u hu

private theorem reparamTarget_scale {u : SewingParameters 1 0} (hu : u ∈ reparamTarget) :
    scaleAt u ∈ Ioo 0 maxNormalizedScale :=
  ⟨scaleAt_pos hu.1, hu.2⟩

private theorem inverseLog_mem {q : ℝ} (hq : q ∈ Ioo 0 maxNormalizedScale) :
    1 - sewingWeight * fromNormalizedScale q ∈ Ioo 0 1 := by
  have hprod := mul_pos sewingWeight_pos (inverseDilation_pos hq)
  have hlt := (lt_div_iff₀ sewingWeight_pos).1 (inverseDilation_lt hq)
  constructor <;> linarith

private theorem reparamInverse_mem (u : SewingParameters 1 0) (hu : u ∈ reparamTarget) :
    SewingPositive (reparamInverse u) := by
  apply (sewingPositive_iff_parameter _).mpr
  rw [reparamInverse, parameter_oneNodeParameter]
  have h := inverseLog_mem (reparamTarget_scale hu)
  exact neg_pos.mpr (Real.log_neg h.1 h.2)

private theorem reparam_left_inv (u : SewingParameters 1 0) (hu : SewingPositive u) :
    reparamInverse (reparam u) = u := by
  rw [reparamInverse, reparam_scale u hu, inverseDilation_normalizedScale u hu]
  have he : 1 - sewingWeight * secondInputSewingDilation u = Real.exp (-(parameter u)) := by
    rw [secondDilation_eq_exp, mul_comm sewingWeight, div_mul_cancel₀ _ sewingWeight_pos.ne']
    ring
  rw [he, Real.log_exp, neg_neg, oneNodeParameter_parameter]

private theorem reparam_right_inv (u : SewingParameters 1 0) (hu : u ∈ reparamTarget) :
    reparam (reparamInverse u) = u := by
  have hq := reparamTarget_scale hu
  have hs : secondInputSewingDilation (reparamInverse u) = fromNormalizedScale (scaleAt u) := by
    rw [secondDilation_eq_exp, reparamInverse, parameter_oneNodeParameter, neg_neg,
      Real.exp_log (inverseLog_mem hq).1]
    field_simp [sewingWeight_pos.ne']
    ring
  rw [reparam, normalizedScale, hs, normalizedScale_inverseDilation hq, secondInputReflectedParameter]
  have h : 1 - 4 * scaleAt u = Real.exp (-(parameter u)) := by
    unfold scaleAt oneNodeScale
    ring
  rw [h, Real.log_exp, neg_neg, oneNodeParameter_parameter]

private theorem open_positiveSource : IsOpen positiveSource := by
  have heq : positiveSource = parameter ⁻¹' Ioi (0 : ℝ) := by
    ext u
    exact sewingPositive_iff_parameter u
  rw [heq]
  exact isOpen_Ioi.preimage continuous_parameter

private theorem continuousOn_reparam : ContinuousOn reparam positiveSource := by
  have hd := contDiff_secondInputSewingDilation.continuous.continuousOn (s := positiveSource)
  have hq : ContinuousOn normalizedScale positiveSource :=
    hd.div (continuousOn_const.add hd) fun u hu ↦ by
      have h := secondInputSewingDilation_pos u hu
      positivity
  have he : ContinuousOn (fun u ↦ 1 - 4 * normalizedScale u) positiveSource :=
    continuousOn_const.sub (continuousOn_const.mul hq)
  have hl := he.log fun u hu ↦
    (show 0 < 1 - 4 * normalizedScale u by
      linarith [normalizedScale_lt u hu, maxNormalizedScale_lt_quarter]).ne'
  exact continuous_oneNodeParameter.comp_continuousOn hl.neg

private theorem continuousOn_reparamInverse : ContinuousOn reparamInverse reparamTarget := by
  have hs := contDiff_scaleAt.continuous.continuousOn (s := reparamTarget)
  have hd : ContinuousOn (fun u ↦ fromNormalizedScale (scaleAt u)) reparamTarget :=
    hs.div (continuousOn_const.sub hs) fun u hu ↦ by
      have h := (reparamTarget_scale hu).2
      linarith [maxNormalizedScale_lt_quarter]
  have he : ContinuousOn (fun u ↦ 1 - sewingWeight * fromNormalizedScale (scaleAt u)) reparamTarget :=
    continuousOn_const.sub (continuousOn_const.mul hd)
  have hf := he.log fun _ hu ↦ (inverseLog_mem (reparamTarget_scale hu)).1.ne'
  exact continuous_oneNodeParameter.comp_continuousOn hf.neg

private def reparamChart : OpenPartialHomeomorph (SewingParameters 1 0) (SewingParameters 1 0) where
  toFun := reparam
  invFun := reparamInverse
  source := positiveSource
  target := reparamTarget
  map_source' := reparam_mem
  map_target' := reparamInverse_mem
  left_inv' := reparam_left_inv
  right_inv' := reparam_right_inv
  open_source := open_positiveSource
  open_target := open_positiveSource.inter (isOpen_lt contDiff_scaleAt.continuous continuous_const)
  continuousOn_toFun := continuousOn_reparam
  continuousOn_invFun := continuousOn_reparamInverse

/-- One genuine positive parameter with the actual common-source parent. -/
def secondInputSewingChart : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3) :=
  reparamChart.trans oneNodeSecondSewingChart

theorem secondInputSewingChart_source : secondInputSewingChart.source = {u | SewingPositive u} := by
  rw [secondInputSewingChart, OpenPartialHomeomorph.trans_source]
  ext u
  exact ⟨And.left, fun hu ↦ ⟨hu, (reparam_mem u hu).1⟩⟩

theorem secondInputSewingChart_apply_of_positive (u : SewingParameters 1 0) (hu : SewingPositive u) :
    (secondInputSewingChart u).val =
      (secondInputParent (secondInputSewingRadius u)
        (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u)).val := by
  have hq : normalizedScale u = secondInputNormalizedScale (secondInputSewingRadius u)
      (secondInputSewingRadius_pos u hu) := by
    unfold normalizedScale secondInputNormalizedScale
    rw [secondInputSewingDilation_eq u hu]
  have hsmall := (normalizedScale_lt u hu).trans maxNormalizedScale_lt_quarter
  rw [hq] at hsmall
  change oneNodeSecondParentDomain (reparam u) = _
  rw [reparam, hq]
  exact (secondInputParent_eq_reflected _ _ _ hsmall).symm

theorem secondInputSewingRadius_tendsto_zero (seq : ℕ → SewingParameters 1 0)
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    Tendsto (fun k ↦ secondInputSewingRadius (seq k)) atTop (𝓝 0) := by
  have h := secondInputSewingRadius_contDiff.continuous.continuousAt.tendsto.comp hzero
  simpa only [Function.comp_def, secondInputSewingRadius_zero oneNodeParameter_nodal] using h

private theorem reparamInverse_tendsto_zero (seq : ℕ → SewingParameters 1 0)
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    Tendsto (fun k ↦ reparamInverse (seq k)) atTop (𝓝 (oneNodeParameter 0)) := by
  have hs' := contDiff_scaleAt.continuous.continuousAt.tendsto.comp hzero
  have hs : Tendsto (fun k ↦ scaleAt (seq k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, scaleAt_zero oneNodeParameter_nodal] using hs'
  have hd := hs.div (tendsto_const_nhds.sub hs) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  have hd' : Tendsto (fun k ↦ fromNormalizedScale (scaleAt (seq k))) atTop (𝓝 0) := by
    rw [zero_div] at hd
    exact hd.congr fun k ↦ Pi.div_apply _ _ k
  have harg := (tendsto_const_nhds (x := (1 : ℝ))).sub (hd'.const_mul sewingWeight)
  have harg' : Tendsto (fun k ↦ 1 - sewingWeight * fromNormalizedScale (scaleAt (seq k)))
      atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using harg
  have hl := (Real.continuousAt_log (x := (1 : ℝ)) one_ne_zero).tendsto.comp harg'
  have hl' : Tendsto (fun k ↦ -Real.log (1 - sewingWeight * fromNormalizedScale (scaleAt (seq k))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.log_one, neg_zero] using hl.neg
  exact (continuous_oneNodeParameter.tendsto 0).comp hl'

/-- The actual common-source chart recovers an arbitrary normalized sequence
with the prescribed second two-triangle limit on a tail. -/
theorem secondInputSewing_recoversTree {O : Type} (X Y : Fin 3 → O) (ds : ℕ → Domain 3)
    (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (hlim : ∃ φ, TreeConformalLimit (oneNodeSecondParentLabels X Y) ds (twoTriangleTree 1 X Y) φ) :
    ∃ seq : ℕ → SewingParameters 1 0,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧ (secondInputSewingChart (seq k)).val = ds k) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) := by
  obtain ⟨seq, hseq, hzero⟩ := oneNodeSecond_recoversTree X Y ds hds hlim
  refine ⟨fun k ↦ reparamInverse (seq k), ?_, reparamInverse_tendsto_zero seq hzero⟩
  have hs' := contDiff_scaleAt.continuous.continuousAt.tendsto.comp hzero
  have hs : Tendsto (fun k ↦ scaleAt (seq k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, scaleAt_zero oneNodeParameter_nodal] using hs'
  have hQ : 0 < maxNormalizedScale := by
    unfold maxNormalizedScale
    positivity [sewingWeight_pos]
  filter_upwards [hseq, hs.eventually (Iio_mem_nhds hQ)] with k hk hsmall
  have ht : seq k ∈ reparamTarget := ⟨hk.1, hsmall⟩
  refine ⟨reparamInverse_mem _ ht, ?_⟩
  change oneNodeSecondParentDomain (reparam (reparamInverse (seq k))) = ds k
  rw [reparam_right_inv _ ht]
  exact hk.2

end JainFirst.NativeInterface.V2.CommonOutputSewing
