module

public import JainFirst.NativeInterface.PolygonRectangleMorrey
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckActualCore
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all TauCeti.Analysis.Sobolev.Strip.Jet

/-! The exact closed-strip value at the literal node has the original
exponential control on the completed raw source. No coordinate frame,
brane tangent inverse, or glued target is changed. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscRightInverse

open Floer NativeInterface NativeInterface.V2 TauCeti.StripSobolev
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (stripJet_eq_smul_pointJet)
open JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff (dense_original_completedTraceCore)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem raw_weightedNodeValue_of_core [CompleteSpace E] :
    ∃ A : ℝ≥0, ∀ (δ : ℝ), 0 ≤ δ → ∀ (ξ : Point → E),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      ∀ (v : Lp (E × E × E) 4 μ),
        (v : Point → E × E × E) =ᵐ[μ] stripJet δ ξ →
        ∀ (s t : ℝ), t ∈ Icc (0 : ℝ) 1 →
          ‖ξ (s,t)‖ ≤ (A : ℝ) * Real.exp (-δ * (|s| - 1)) * ‖v‖ := by
  obtain ⟨A,hA⟩ := exists_enorm_le_rectangle_eLpNorm_jet (V := E) (p := 4) (by norm_num)
  refine ⟨A,fun δ hδ ξ hξ v hv s t ht ↦ ?_⟩
  let Ω := Ioo (s - 1) (s + 1) ×ˢ Ioo (0 : ℝ) 1
  let K := Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1
  let μΩ := (volume : Measure Point).restrict Ω
  let c := Real.exp (-δ * (|s| - 1))
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩS : Ω ⊆ Floer.openStrip := fun _ hq ↦ hq.2
  have hΩC : Ω ⊆ Floer.closedStrip := fun _ hq ↦ Ioo_subset_Icc_self (hΩS hq)
  have hK : K ⊆ Floer.closedStrip := fun _ hq ↦ hq.2
  have hμ : μΩ ≤ μ := Measure.restrict_mono hΩS (le_refl (volume : Measure Point))
  have hξΩ : ContDiffOn ℝ 1 ξ Ω := (hξ.of_le (by simp)).mono hΩC
  have hj : ContinuousOn (jet ξ) Ω := by
    have hd := hξΩ.continuousOn_fderiv_of_isOpen hΩo le_rfl
    rw [show jet ξ = (fun p ↦ (ξ p,fderiv ℝ ξ p (1,0),fderiv ℝ ξ p (0,1))) from
      funext (jet_apply ξ)]
    exact hξΩ.continuousOn.prodMk
      ((hd.clm_apply (continuousOn_const (c := (1,0)))).prodMk
        (hd.clm_apply (continuousOn_const (c := (0,1)))))
  have hcmp : ∀ᵐ q ∂μΩ, ‖jet ξ q‖ ≤ c * ‖v q‖ := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet,hv.filter_mono (ae_mono hμ)]
      with q hq hraw
    have hr : |s| - 1 ≤ |q.1| := by
      have hd : |s - q.1| ≤ 1 := abs_le.2 ⟨by linarith [hq.1.2],by linarith [hq.1.1]⟩
      have h := abs_add_le (s - q.1) q.1
      rw [sub_add_cancel] at h
      linarith
    rw [hraw,stripJet_eq_smul_pointJet δ ξ (hΩS hq)]
    change ‖jet ξ q‖ ≤ c * ‖Real.exp (δ * |q.1|) • jet ξ q‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← mul_assoc]
    have hscale : 1 ≤ c * Real.exp (δ * |q.1|) := by
      rw [show c * Real.exp (δ * |q.1|) = Real.exp (δ * (|q.1| - (|s| - 1))) by
        dsimp [c]
        rw [← Real.exp_add]
        congr 1
        ring]
      exact Real.one_le_exp (mul_nonneg hδ (sub_nonneg.2 hr))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hscale (norm_nonneg (jet ξ q))
  have hlp : eLpNorm (jet ξ) 4 μΩ ≤ ENNReal.ofReal c * eLpNorm (v : Point → E × E × E) 4 μ :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hj.aestronglyMeasurable hΩo.measurableSet) hcmp 4).trans
      (mul_le_mul_right (eLpNorm_mono_measure (v : Point → E × E × E) hμ) _)
  have hh : ‖ξ (s,t)‖ₑ ≤ (A : ℝ≥0∞) * (ENNReal.ofReal c * ‖v‖ₑ) := by
    rw [Lp.eNorm_def]
    exact (hA s hξΩ (hξ.continuousOn.mono hK) t ht).trans (mul_le_mul_right hlp _)
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have hfin : (A : ℝ≥0∞) * (ENNReal.ofReal c * ‖v‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top)
  simpa only [toReal_eNorm,ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal hc,mul_assoc] using ENNReal.toReal_mono hfin hh


/-- One constant controls the weighted norm of the genuine point reader
on the old growing raw strip completion, including either boundary.
The hypothesis is its literal smooth-jet readback, so this estimates
the original reader rather than constructing a replacement. -/
theorem exists_literalWeightedStripPointReader_exp_opNorm [CompleteSpace E]
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C ≥ (0 : ℝ), ∀ (planes : Bool → ℝ → Submodule ℝ E)
      (s t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) (read : StripW1p δ planes 4 →L[ℝ] E),
      (∀ (ξ : Point → E) (u : StripW1p δ planes 4),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (u.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ → read u = ξ (s,t)) →
      ‖(Real.exp (δ * |s|)) • read‖ ≤ C := by
  obtain ⟨A,hA⟩ := raw_weightedNodeValue_of_core (E := E)
  let C : ℝ := (A : ℝ) * Real.exp δ
  have hC : 0 ≤ C := mul_nonneg A.property (Real.exp_pos _).le
  refine ⟨C,hC,fun planes s t ht read hRead ↦ ?_⟩
  let X := StripW1p δ planes 4
  let L : X →L[ℝ] E := (Real.exp (δ * |s|)) • read
  let good : Set X := {u | ‖L u‖ ≤ C * ‖u‖}
  have hgood : IsClosed good := isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
  have hdense := dense_original_completedTraceCore δ planes
  have hh : {u : X | u.val ∈ stripCore δ planes 4} ⊆ good := by
    rintro u ⟨ξ,hξ,_,_,hu⟩
    change ‖L u‖ ≤ C * ‖u‖
    have hRaw : ‖ξ (s,t)‖ ≤ (A : ℝ) * Real.exp (-δ * (|s| - 1)) * ‖u‖ :=
      hA δ hδ ξ hξ u.val hu s t ht
    rw [show L u = Real.exp (δ * |s|) • read u from rfl,
      hRead ξ u hξ hu,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (δ * |s|) * ((A : ℝ) * Real.exp (-δ * (|s| - 1)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hRaw (Real.exp_pos _).le
      _ = C * ‖u‖ := by
        dsimp [C]
        rw [show Real.exp δ = Real.exp (δ * |s|) * Real.exp (-δ * (|s| - 1)) by
          rw [← Real.exp_add]; congr 1; ring]
        ring
  exact ContinuousLinearMap.opNorm_le_bound L hC fun u ↦
    closure_minimal hh hgood (hdense u)

/-- The exact existing V2 vanishing reader, evaluated at the literal
closed-strip point. Both the underlying completion and its stored
vanishing representative are unchanged. -/
def literalRawStripPointValue [FiniteDimensional ℝ E] (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ E) (z : Point) (hz : z ∈ Floer.closedStrip) :
    StripW1p δ planes 4 →L[ℝ] E := by
  let R := (exists_growingStrip_vanishingRepresentative δ hδ planes).choose
  exact LinearMap.mkContinuous
    { toFun := fun x ↦ R x ⟨z,hz⟩
      map_add' := fun x y ↦ by rw [map_add]; rfl
      map_smul' := fun r x ↦ by rw [map_smul]; rfl }
    ‖R‖ (fun x ↦ by
      change ‖R x ⟨z,hz⟩‖ ≤ ‖R‖ * ‖x‖
      calc
        ‖R x ⟨z,hz⟩‖ ≤ ‖R x‖ := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact (R x).toBCF.norm_coe_le_norm _
        _ ≤ ‖R‖ * ‖x‖ := R.le_opNorm x)

/-- The original raw exponential norm controls the precise existing V2
reader at the actual node, including both native boundary values. -/
theorem exists_literalRawStripPointValue_exp_opNorm [FiniteDimensional ℝ E]
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C ≥ (0 : ℝ), ∀ (planes : Bool → ℝ → Submodule ℝ E)
      (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      ‖(Real.exp (δ * |s|)) • literalRawStripPointValue δ hδ planes (s,t)
        (show (s,t) ∈ Floer.closedStrip from ht)‖ ≤ C := by
  obtain ⟨C,hC,hBound⟩ := exists_literalWeightedStripPointReader_exp_opNorm (E := E) δ hδ
  refine ⟨C,hC,fun planes s t ht ↦ ?_⟩
  apply hBound planes s t ht
  intro ξ u hξ hu
  exact (exists_growingStrip_vanishingRepresentative δ hδ planes).choose_spec.1 ξ u hξ hu
    ⟨(s,t),show (s,t) ∈ Floer.closedStrip from ht⟩

end JainFirst.Unconditional.DiscRightInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_literalRawStripPointValue_exp_opNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_literalRawStripPointValue_exp_opNorm
