module

public import JainFirst.Native.StripAnalysis.StripChartLocalInverse
public import JainFirst.Native.BlockF2FibreFieldBounds
public import JainFirst.Native.StripAnalysis.StripCutoffSpliceSymbol

/-!
The reverse coefficient defect is the forward defect conjugated by
the actual inverse frame, including its **full first jet**. This is
the estimate used by the native source cut, not an extra vanishing
assumption on the linearization about the actual preglue.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open NativeInterface.V2 Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField norm_stripFibreJetField_le)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Symbol" => (Jet →L[ℝ] V)

/-- The literal reverse comparison at a point in the true splice
frame domain. Both inverses are taken of the exact frame at that
point and its first product-rule jet. -/
theorem norm_reverse_frameSymbol_defect_le
    {z : Point} {B C : Point → Endo} (hB : DifferentiableAt ℝ B z)
    (hC : DifferentiableAt ℝ C z)
    (hBC : ∀ᶠ w in 𝓝 z, LeftInverse (B w) (C w))
    (hCB : ∀ᶠ w in 𝓝 z, LeftInverse (C w) (B w))
    (M N : Symbol) {ε c d : ℝ} (hε : 0 ≤ ε)
    (hValue : ‖C z‖ ≤ c) (hDeriv : ‖fderiv ℝ C z‖ ≤ d)
    (hForward : ‖M.comp (stripFibreJetField B z) - (B z).comp N‖ ≤ ε) :
    ‖N.comp (stripFibreJetField C z) - (C z).comp M‖ ≤ c * (ε * (c + d)) := by
  let Err := M.comp (stripFibreJetField B z) - (B z).comp N
  let J := stripFibreJetField C z
  have hRawInv : LeftInverse (stripFibreJetField B z) J :=
    stripFibreJetField_leftInverse_of_eventually hC hB hBC
  have hValueInv : LeftInverse (C z) (B z) := mem_of_mem_nhds hCB
  have hEq : N.comp J - (C z).comp M = -((C z).comp (Err.comp J)) := by
    apply ContinuousLinearMap.ext
    intro x
    change N (J x) - C z (M x) =
      -(C z (M (stripFibreJetField B z (J x)) - B z (N (J x))))
    rw [hRawInv, map_sub, hValueInv]
    abel
  have hJ : ‖J‖ ≤ c + d :=
    (norm_stripFibreJetField_le C z).trans (add_le_add hValue hDeriv)
  have hc : 0 ≤ c := (norm_nonneg _).trans hValue
  rw [hEq, norm_neg]
  calc
    _ ≤ ‖C z‖ * ‖Err.comp J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ c * (‖Err‖ * ‖J‖) :=
      mul_le_mul hValue (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) hc
    _ ≤ c * (ε * (c + d)) := mul_le_mul_of_nonneg_left
      (mul_le_mul hForward hJ (norm_nonneg _) hε) hc

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
