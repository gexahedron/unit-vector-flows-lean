module

public import JainFirst.Native.StripAnalysis.JetOperator
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The bounded coefficient of a variable native strip differential

The coefficient acts on the actual value and two first derivative slots of
the literal weighted jet. Bounded continuous principal and zeroth-order
fields give its essentially bounded representative.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripOpen_ae)

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

/-- The actual Cauchy–Riemann symbol on the three native raw slots. -/
@[expose] def stripCRJetCoefficient (J S : Endomorphism) : Symbol :=
  let fst := ContinuousLinearMap.fst ℝ V (V × V)
  let snd := ContinuousLinearMap.snd ℝ V (V × V)
  let ds := (ContinuousLinearMap.fst ℝ V V).comp snd
  let dt := (ContinuousLinearMap.snd ℝ V V).comp snd
  ds + J.comp dt + S.comp fst

theorem stripCRJetCoefficient_apply (J S : Endomorphism) (q : V × V × V) :
    stripCRJetCoefficient J S q = q.2.1 + J q.2.2 + S q.1 := rfl

theorem norm_stripCRJetCoefficient_le (J S : Endomorphism) :
    ‖stripCRJetCoefficient J S‖ ≤ 1 + ‖J‖ + ‖S‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  have hs : ‖q.2.1‖ ≤ ‖q‖ := (norm_fst_le q.2).trans (norm_snd_le q)
  have ht : ‖q.2.2‖ ≤ ‖q‖ := (norm_snd_le q.2).trans (norm_snd_le q)
  rw [stripCRJetCoefficient_apply]
  calc
    _ ≤ ‖q.2.1‖ + ‖J q.2.2‖ + ‖S q.1‖ := (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖q‖ + ‖J‖ * ‖q‖ + ‖S‖ * ‖q‖ := add_le_add
      (add_le_add hs ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg J))))
      ((S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) (norm_nonneg S)))
    _ = _ := by rw [add_mul, add_mul, one_mul]

/-- Actual bounded variable coefficients determine the literal completed
operator without any choice of representative on the boundary. -/
theorem exists_stripCRJetCoefficient_lp (J S : Point → Endomorphism)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    {B C : ℝ} (hJb : ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ B)
    (hSb : ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C) :
    ∃ M : Lp Symbol ∞ μStrip, ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M z q = q.2.1 + J z q.2.2 + S z q.1 := by
  let f := fun z ↦ stripCRJetCoefficient (J z) (S z)
  have hcont : ContinuousOn f Floer.openStrip :=
    (continuousOn_const.add (hJ.clm_comp continuousOn_const)).add
      (hS.clm_comp continuousOn_const)
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hm : MemLp f ∞ μStrip := by
    apply memLp_top_of_bound (hcont.aestronglyMeasurable ho.measurableSet) (1 + B + C)
    filter_upwards [stripOpen_ae] with z hz
    exact (norm_stripCRJetCoefficient_le (J z) (S z)).trans
      (add_le_add (add_le_add le_rfl (hJb z hz)) (hSb z hz))
  refine ⟨hm.toLp f, ?_⟩
  filter_upwards [hm.coeFn_toLp] with z hz
  intro q
  change hm.toLp f z = f z at hz
  rw [hz, stripCRJetCoefficient_apply]

end JainFirst.Native.StripAnalysis
