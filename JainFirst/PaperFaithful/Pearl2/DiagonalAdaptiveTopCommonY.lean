module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier

/-! The literal top curvature cut over the original minimum-based nullary data. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision MorseCarriers TopCommonHalfTrajectory TopUnary TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

/-- The top output is the moving mark. Starting the cyclic order there
reverses the insertion-position convention of the minimum output-first chart. -/
def topCommonNodeSlot (upper : Bool) : Fin 2 := nodeSlot (!upper)

/-- The root markings in output-followed-by-inputs cyclic order, obtained
by choosing the physical top output as the start of the already ordered root. -/
def topCommonRootMark (upper : Bool) (j : Fin 3) : discBoundary :=
  rootMark upper (j + (if upper then 1 else 2))

theorem topCommonRootMark_output (i : Fin 3) (upper : Bool) :
    ((topCommonRootMark upper 0 : ℂ) : OnePoint ℂ) = (target i upper).secondMark.val := by
  cases upper <;> rfl

theorem topCommonRootMark_input (i : Fin 3) (upper : Bool) :
    ((topCommonRootMark upper (topCommonNodeSlot upper).rev.succ : ℂ) : OnePoint ℂ) =
      (target i upper).tree.mark.val := by
  cases upper <;> rfl

theorem topCommonRootMark_inserted (i : Fin 3) (upper : Bool) :
    ((topCommonRootMark upper (topCommonNodeSlot upper).succ : ℂ) : OnePoint ℂ) =
      ((target i upper).tree.flag (.inl ⟨0, by rw [target_nodes]; decide⟩) : OnePoint ℂ) := by
  cases upper <;> rfl

private def topCommonRootAngle (upper : Bool) (j : Fin 3) : ℝ :=
  if upper then ![-Real.pi / 2, 0, Real.pi] j else ![Real.pi / 2, Real.pi, 2 * Real.pi] j

private theorem topCommonRootAngle_exp (upper : Bool) (j : Fin 3) :
    (topCommonRootMark upper j : ℂ) = Complex.exp ((topCommonRootAngle upper j : ℂ) * Complex.I) := by
  cases upper <;> fin_cases j <;>
    norm_num [topCommonRootMark, rootMark, topCommonRootAngle, posI, negOne, negI,
      FirstUnaryMorseBoundary.firstMark_value, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      Complex.exp_neg_pi_div_two_mul_I, Complex.exp_two_pi_mul_I]

/-- The reindexed marks admit increasing real arguments over less than
one full turn starting from the physical output. -/
theorem topCommonRootMark_counterclockwise (upper : Bool) :
    ∃ θ : Fin 3 → ℝ, StrictMono θ ∧ θ 2 < θ 0 + 2 * Real.pi ∧
      ∀ j, (topCommonRootMark upper j : ℂ) = Complex.exp ((θ j : ℂ) * Complex.I) := by
  refine ⟨topCommonRootAngle upper, ?_, ?_, topCommonRootAngle_exp upper⟩
  · intro a b hab
    cases upper <;> fin_cases a <;> fin_cases b <;>
      norm_num at hab <;> norm_num [topCommonRootAngle] <;> linarith only [Real.pi_pos]
  · cases upper <;> norm_num [topCommonRootAngle] <;> linarith only [Real.pi_pos]

/-- The genuine zero-disc Y in the top curvature insertion. The two
external equations are the plateau equations and the inserted input
uses the original adapted field of the minimum. -/
structure TopCommonMinimumY where
  node : TrineLevel
  externalInput : TopCommonInput 1 node
  externalOutput : TopCommonOutput 1 node
  insertedInput : ForwardEdge trineAdaptiveField node p₀

theorem TopCommonMinimumY.node_eq (a : TopCommonMinimumY) : a.node = p₀ := by
  let e := topCommonTrineEquiv 1
  let p := e.symm a.node
  have h := Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
    isPreconnected_Ici (unrotateInput 1 a.externalInput) (Ici_mem_atTop 0))
  have hp : p = p₃ := input_start_eq_top ((trineAdaptive_same_stable 3 p).1 h)
  exact (e.apply_symm_apply a.node).symm.trans ((congrArg e hp).trans topCommonTrineEquiv_endpoint)

private theorem minimum_limit (l : Filter ℝ) : Tendsto (fun t ↦ Φ t p₀) l (𝓝 p₀) :=
  tendsto_const_nhds.congr (fun t ↦ (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
    (trineShearMorsePoint_critical 0) t).symm)

def topCommonMinimumY : TopCommonMinimumY where
  node := p₀
  externalInput := by
    rw [← topCommonTrineEquiv_endpoint]
    exact ofFlow (hzero := mem_Ici.2 le_rfl) (Ici_mem_atTop 0) far_atTop (top_limit atTop)
  externalOutput := by
    rw [← topCommonTrineEquiv_endpoint]
    exact ofFlow (hzero := mem_Iic.2 le_rfl) (Iic_mem_atBot 0) far_atBot (top_limit atBot)
  insertedInput := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0) (minimum_limit atTop)

theorem topCommonMinimumY_unique (a : TopCommonMinimumY) : a = topCommonMinimumY := by
  have h := a.node_eq
  obtain ⟨p, x, z, y⟩ := a
  change p = p₀ at h
  subst p
  rw [TopCommonHalfTrajectory.eq_of_same_node isPreconnected_Ici x topCommonMinimumY.externalInput,
    TopCommonHalfTrajectory.eq_of_same_node isPreconnected_Iic z topCommonMinimumY.externalOutput,
    HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted isPreconnected_Ici y topCommonMinimumY.insertedInput]
  rfl

theorem topCommonMinimumY_card : Nat.card TopCommonMinimumY = 1 := by
  let : Unique TopCommonMinimumY := ⟨⟨topCommonMinimumY⟩, topCommonMinimumY_unique⟩
  exact Nat.card_unique

def TopCommonMinimumY.orderedInput (a : TopCommonMinimumY) (upper : Bool) (j : Fin 2) :
    Ici (0 : ℝ) → TrineLevel :=
  if j = topCommonNodeSlot upper then a.insertedInput.curve else a.externalInput.curve

theorem topCommonMinimumY_matches_nullary (a : TopCommonMinimumY) (i : Fin 3) :
    a.node = (normalizedRaw i).disc.map.val.eval ((normalizedRaw i).disc.mark 0) := by
  rw [a.node_eq, (normalizedRaw i).eval_first, trineShearMorsePoint_zero]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
