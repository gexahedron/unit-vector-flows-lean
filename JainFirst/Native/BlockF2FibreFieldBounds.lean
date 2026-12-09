module

public import JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Native.BlockF2ClosedCore
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Bounds for variable strip fibre maps

A uniform bound on a fibre map and its first derivative gives an essentially
bounded raw jet symbol, with no bound required on higher derivatives.
-/

public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Point := ℝ × ℝ
private abbrev Jet (V : Type) := V × V × V
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The norm bound for the first jet lift in the raw product norm. -/
theorem norm_stripFibreJetField_le (A : (ℝ × ℝ) → V →L[ℝ] W) (z : ℝ × ℝ) :
    ‖stripFibreJetField A z‖ ≤ ‖A z‖ + ‖fderiv ℝ A z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hval (w : V) (hw : ‖w‖ ≤ ‖v‖) : ‖A z w‖ ≤ ‖A z‖ * ‖v‖ :=
    ((A z).le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hderiv (e : Point) (he : ‖e‖ ≤ 1) :
      ‖fderiv ℝ A z e v.1‖ ≤ ‖fderiv ℝ A z‖ * ‖v‖ := by
    have hdir : ‖fderiv ℝ A z e‖ ≤ ‖fderiv ℝ A z‖ := by
      exact ((fderiv ℝ A z).le_opNorm e).trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg _))
    exact ((fderiv ℝ A z e).le_opNorm v.1).trans
      (mul_le_mul hdir (norm_fst_le v) (norm_nonneg _) (norm_nonneg (fderiv ℝ A z)))
  have hslot (w : V) (hw : ‖w‖ ≤ ‖v‖) (e : Point) (he : ‖e‖ ≤ 1) :
      ‖A z w + fderiv ℝ A z e v.1‖ ≤ (‖A z‖ + ‖fderiv ℝ A z‖) * ‖v‖ := by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hval w hw) (hderiv e he))
  rw [stripFibreJetField_apply, Prod.norm_def, Prod.norm_def]
  refine max_le ((hval _ (norm_fst_le v)).trans ?_) (max_le ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A z)))
      (norm_nonneg _)
  · exact hslot _ ((norm_fst_le v.2).trans (norm_snd_le v)) (1, 0) (by simp)
  · exact hslot _ ((norm_snd_le v.2).trans (norm_snd_le v)) (0, 1) (by simp)

private theorem continuousOn_stripFibreJetField (A : Point → V →L[ℝ] W)
    (hA : ContDiffOn ℝ 1 A Floer.openStrip) :
    ContinuousOn (stripFibreJetField A) Floer.openStrip := by
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hc := hA.continuousOn
  have hd : ContinuousOn (fderiv ℝ A) Floer.openStrip :=
    hA.continuousOn_fderiv_of_isOpen ho le_rfl
  let value := ContinuousLinearMap.fst ℝ V (V × V)
  let ds := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let dt := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  have hs : ContinuousOn (fun z ↦ fderiv ℝ A z (1, 0)) Floer.openStrip :=
    hd.clm_apply continuousOn_const
  have ht : ContinuousOn (fun z ↦ fderiv ℝ A z (0, 1)) Floer.openStrip :=
    hd.clm_apply continuousOn_const
  have hv := hc.clm_comp (continuousOn_const (c := value))
  have hds := (hc.clm_comp (continuousOn_const (c := ds))).add
    (hs.clm_comp (continuousOn_const (c := value)))
  have hdt := (hc.clm_comp (continuousOn_const (c := dt))).add
    (ht.clm_comp (continuousOn_const (c := value)))
  let e : ((Jet V →L[ℝ] W) × (Jet V →L[ℝ] W)) ≃ₗᵢ[ℝ] (Jet V →L[ℝ] W × W) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  let e' : ((Jet V →L[ℝ] W) × (Jet V →L[ℝ] W × W)) ≃ₗᵢ[ℝ] (Jet V →L[ℝ] Jet W) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  have hh := e.continuous.comp_continuousOn (hds.prodMk hdt)
  exact e'.continuous.comp_continuousOn (hv.prodMk hh)

/-- Uniform bounds on a smooth fibre map and its first derivative provide the
bounded symbol required for transport of the raw weighted strip. -/
theorem memLp_top_stripFibreJetField_of_bound (A : (ℝ × ℝ) → V →L[ℝ] W)
    (hA : ContDiffOn ℝ 1 A Floer.openStrip) (M : ℝ)
    (hM : ∀ z ∈ Floer.openStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M) :
    MemLp (stripFibreJetField A) ∞ μStrip := by
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  apply memLp_top_of_bound
    ((continuousOn_stripFibreJetField A hA).aestronglyMeasurable ho.measurableSet) M
  filter_upwards [stripOpen_ae] with z hz
  exact (norm_stripFibreJetField_le A z).trans (hM z hz)

end JainFirst.Native.Slice.Block
