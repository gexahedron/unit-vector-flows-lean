module

public import JainFirst.Native.BlockF2FibreFieldBounds
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A physical scalar cutoff acts on the literal curved-boundary strip
completion. We reuse the completed variable fibre-map transport;
no substitute W¹,⁴ space, exponential weight, or boundary plane is used. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open JainFirst.Native.Slice.Block JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000

local notation "Point" => ℝ × ℝ
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def scalarFibre (χ : Point → ℝ) (z : Point) : E →L[ℝ] E :=
  χ z • ContinuousLinearMap.id ℝ E

theorem scalarFibre_contDiff {χ : Point → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (scalarFibre (E := E) χ) :=
  hχ.smul contDiff_const

theorem fderiv_scalarFibre {χ : Point → ℝ} (hχ : ContDiff ℝ ∞ χ) (z : Point) :
    fderiv ℝ (scalarFibre (E := E) χ) z =
      (fderiv ℝ χ z).smulRight (ContinuousLinearMap.id ℝ E) := by
  exact fderiv_smul_const (hχ.differentiable (by simp) z) (ContinuousLinearMap.id ℝ E)

theorem scalarFibre_slots {χ : Point → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (z : Point) (v : E × E × E) :
    stripFibreJetField (scalarFibre (E := E) χ) z v =
      (χ z • v.1, χ z • v.2.1 + fderiv ℝ χ z (1,0) • v.1,
        χ z • v.2.2 + fderiv ℝ χ z (0,1) • v.1) := by
  rw [stripFibreJetField_apply, fderiv_scalarFibre hχ]
  simp [scalarFibre, ContinuousLinearMap.smulRight_apply]

theorem scalarFibre_memLp_top {χ : Point → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) :
    MemLp (stripFibreJetField (scalarFibre (E := E) χ)) ∞ μ := by
  apply memLp_top_stripFibreJetField_of_bound _ ((scalarFibre_contDiff hχ).of_le (by simp)).contDiffOn C
  intro z hz
  have hi : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [fderiv_scalarFibre hχ, ContinuousLinearMap.norm_smulRight_apply]
  exact (add_le_add
    ((ContinuousLinearMap.opNorm_smul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hi))
    (mul_le_of_le_one_right (norm_nonneg _) hi)).trans (hC z hz)

theorem scalarFibre_respects_planes (χ : Point → ℝ)
    (P : Bool → ℝ → Submodule ℝ E) (s : ℝ) :
    MapsTo (scalarFibre (E := E) χ (s,0)) (P false s : Set E) (P false s : Set E) ∧
      MapsTo (scalarFibre (E := E) χ (s,1)) (P true s : Set E) (P true s : Set E) := by
  constructor <;> intro v hv
  · simpa only [scalarFibre,smul_apply,ContinuousLinearMap.id_apply,SetLike.mem_coe] using
      (P false s).smul_mem (χ (s,0)) hv
  · simpa only [scalarFibre,smul_apply,ContinuousLinearMap.id_apply,SetLike.mem_coe] using
      (P true s).smul_mem (χ (s,1)) hv

/-- Multiply on the actual same trace-constrained W¹,⁴ completion. -/
def source (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C) :
    StripW1p δ P 4 →L[ℝ] StripW1p δ P 4 :=
  stripFibreFieldTransport (scalarFibre χ) (scalarFibre_contDiff hχ).contDiffOn
    (scalarFibre_memLp_top hχ hC) δ P P (scalarFibre_respects_planes χ P) 4

theorem source_ae (δ : ℝ) (P : Bool → ℝ → Submodule ℝ E)
    (χ : Point → ℝ) (hχ : ContDiff ℝ ∞ χ) {C : ℝ}
    (hC : ∀ z ∈ Floer.openStrip, ‖χ z‖ + ‖fderiv ℝ χ z‖ ≤ C)
    (b : StripW1p δ P 4) :
    ((source δ P χ hχ hC b).val : Point → E × E × E) =ᵐ[μ] fun z ↦
      (χ z • (b.val z).1,
        χ z • (b.val z).2.1 + fderiv ℝ χ z (1,0) • (b.val z).1,
        χ z • (b.val z).2.2 + fderiv ℝ χ z (0,1) • (b.val z).1) := by
  filter_upwards [stripFibreFieldTransport_ae (scalarFibre χ)
    (scalarFibre_contDiff hχ).contDiffOn (scalarFibre_memLp_top hχ hC)
    δ P P (scalarFibre_respects_planes χ P) 4 b] with z hz
  exact hz.trans (scalarFibre_slots hχ z _)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.source_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.source_ae
