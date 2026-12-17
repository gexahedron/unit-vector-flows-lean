module

public import JainFirst.Native.StripAnalysis.StripBinaryProductCarrier
public import JainFirst.Unconditional.MovingEndCoverage.Symbol
import all JainFirst.NativeInterface.V2.StripSpaces

/-! Localize the real increment in the zeroth jet entry on the fixed
parameter window. All trace spaces use the restriction of one operator
on the ambient L4 space, so its norm bound is independent of the neck. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.MovingEndCoverage

open NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "Full" => ((E × ℝ) × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

def slab (R : ℝ) : Set Point := Icc (-R) R ×ˢ Icc (0 : ℝ) 1

theorem slab_compact (R : ℝ) : IsCompact (slab R) :=
  isCompact_Icc.prod isCompact_Icc

def incrementField (δ R : ℝ) : Point → ℝ :=
  (slab R).indicator fun z ↦ Real.exp (δ * |z.1|)

theorem increment_mem (δ R : ℝ) : MemLp (incrementField δ R) 4 ν := by
  let f : Point → ℝ := fun z ↦ Real.exp (δ * |z.1|)
  have hf : Continuous f := by unfold f; fun_prop
  have hc := slab_compact R
  let _ : IsFiniteMeasure ((ν).restrict (slab R)) :=
    isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_indicator_iff_restrict hc.measurableSet.nullMeasurableSet).2
    (MemLp.of_bound hf.aestronglyMeasurable C
      ((ae_restrict_mem hc.measurableSet).mono fun z hz ↦ hC z hz))

def jetEmbed : Jet →L[ℝ] Full :=
  (ContinuousLinearMap.inl ℝ E ℝ).prodMap (ContinuousLinearMap.id ℝ (E × E))

def incEmbed : ℝ →L[ℝ] Full :=
  (ContinuousLinearMap.inl ℝ (E × ℝ) (E × E)).comp (ContinuousLinearMap.inr ℝ E ℝ)

def jointJet (δ R : ℝ) : Lp Jet 4 ν × ℝ →L[ℝ] Lp Full 4 ν :=
  ((jetEmbed (E := E)).compLpL 4 ν).coprod
    ((ContinuousLinearMap.id ℝ ℝ).smulRight ((incEmbed (E := E)).compLpL 4 ν
      ((increment_mem δ R).toLp _)))

theorem jointJet_ae (δ R : ℝ) (x : Lp Jet 4 ν) (σ : ℝ) :
    jointJet δ R (x,σ) =ᵐ[ν] fun z ↦
      (((x z).1,σ * incrementField δ R z),(x z).2) := by
  let a := (jetEmbed (E := E)).compLpL 4 ν x
  let b := (increment_mem δ R).toLp _
  let l := (incEmbed (E := E)).compLpL 4 ν b
  change (a + σ • l : Lp Full 4 ν) =ᵐ[ν] _
  filter_upwards [Lp.coeFn_add a (σ • l),Lp.coeFn_smul σ l, (jetEmbed (E := E)).coeFn_compLpL x,
    (incEmbed (E := E)).coeFn_compLpL b, (increment_mem δ R).coeFn_toLp] with z h₁ h₂ h₃ h₄ h₅
  rw [h₁,Pi.add_apply,h₂,Pi.smul_apply]
  change jetEmbed.compLpL 4 ν x z + σ • incEmbed.compLpL 4 ν b z = _
  rw [h₃,h₄]
  change (((x z).1, (0 : ℝ)), (x z).2) + σ • ((0, b z), (0 : E × E)) = _
  rw [show b z = _ from h₅]
  simp [smul_eq_mul]

variable (δ R : ℝ) (P : Bool → ℝ → Submodule ℝ E)

def localizedJet : StripW1p δ P 4 × ℝ →L[ℝ] Lp Full 4 ν :=
  (jointJet δ R).comp ((StripW1p δ P 4).subtypeL.prodMap (ContinuousLinearMap.id ℝ ℝ))

theorem localizedJet_norm : ‖localizedJet δ R P‖ ≤ ‖jointJet (E := E) δ R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  exact (jointJet δ R).le_opNorm (x.1.val,x.2)

end JainFirst.Unconditional.MovingEndCoverage
