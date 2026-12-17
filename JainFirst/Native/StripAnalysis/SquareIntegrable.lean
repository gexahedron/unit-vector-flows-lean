module

public import JainFirst.Native.StripAnalysis.Sobolev
public import JainFirst.StripGluingWeightedEnergy
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PinnedEnds

/-!
# Square integrability from the native growing fourth-power norm

Hölder's inequality and the exponential strip weight give an unweighted L²
jet for every native W¹,⁴ state at any positive weight. This is the analytic
integrability input for the energy of its actual geometric representative.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The full original raw jet becomes square integrable after removing its
positive exponential weight. -/
theorem memLp_unweightedStripJet_two {δ : ℝ} (hδ : 0 < δ)
    (planes : Bool → ℝ → Submodule ℝ E) (b : StripW1p δ planes 4) :
    MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) • b.val z) 2 ν := by
  apply JainFirst.StripGluing.memLp_two_of_pinned_weight hδ
    (fun _ hz ↦ ⟨mem_univ _, Ioo_subset_Icc_self hz⟩)
  have heq : (fun z : Point ↦ Floer.V4.sobolevEndMultiplier δ z •
      (Real.exp (-δ * |z.1|) • b.val z)) = (b.val : Point → E × E × E) := by
    funext z
    simp only [Floer.V4.sobolevEndMultiplier, smul_smul, ← Real.exp_add, neg_mul,
      add_neg_cancel, Real.exp_zero, one_smul]
  rw [heq]
  exact Lp.memLp b.val

/-- The actual native value is square integrable on the infinite strip. -/
theorem memLp_stripSobolevValue_two {δ : ℝ} (hδ : 0 < δ)
    (planes : Bool → ℝ → Submodule ℝ E) (b : StripW1p δ planes 4) :
    MemLp (stripSobolevValue δ hδ.le planes 4 b : Point → E) 2 ν := by
  have hv : MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) • (b.val z).1) 2 ν := by
    have h := (ContinuousLinearMap.fst ℝ E (E × E)).comp_memLp'
      (memLp_unweightedStripJet_two hδ planes b)
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun z ↦
      (ContinuousLinearMap.fst ℝ E (E × E)).map_smul (Real.exp (-δ * |z.1|)) (b.val z)) h
  exact MemLp.ae_eq (stripSobolevValue_ae δ hδ.le planes 4 b).symm hv

/-- The true weak derivative encoded in the raw jet is square integrable. -/
theorem memLp_unweightedStripDerivative_two {δ : ℝ} (hδ : 0 < δ)
    (planes : Bool → ℝ → Submodule ℝ E) (b : StripW1p δ planes 4) :
    MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) • jetDerivativeL (b.val z)) 2 ν := by
  simpa only [Function.comp_def, map_smul] using
    (jetDerivativeL (V := E)).comp_memLp' (memLp_unweightedStripJet_two hδ planes b)

/-- The squared norm of the full unweighted jet has a finite integral. -/
theorem integrable_sq_unweightedStripJet {δ : ℝ} (hδ : 0 < δ)
    (planes : Bool → ℝ → Submodule ℝ E) (b : StripW1p δ planes 4) :
    Integrable (fun z : Point ↦ ‖Real.exp (-δ * |z.1|) • b.val z‖ ^ 2) ν :=
  (memLp_unweightedStripJet_two hδ planes b).integrable_norm_pow (by decide)

end JainFirst.Native.StripAnalysis
