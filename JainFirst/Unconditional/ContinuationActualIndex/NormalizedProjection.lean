module

public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Exact change of trace projectors under the same real frame gauge
used on the original strip. The actual gauge is constant in the
longitudinal direction on both true edge tails, so the original common
rate is retained rather than replaced. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

/-- The same trace projection in its literal conjugate gauge. -/
def indexConjugateProjection (A B X : Endo) : Endo := B.comp (X.comp A)

/-- The exact range is the original trace's pullback under the same
coordinate gauge, and idempotence is inherited without a new projection. -/
theorem indexConjugateProjection_range_idempotent
    (A B X : Endo) (hAB : ∀ x, A (B x) = x) (hBA : ∀ x, B (A x) = x)
    (hX : ∀ x, X (X x) = X x) :
    (indexConjugateProjection A B X).range = X.range.comap A.toLinearMap ∧
      ∀ x, indexConjugateProjection A B X (indexConjugateProjection A B X x) =
        indexConjugateProjection A B X x := by
  constructor
  · ext y
    constructor
    · rintro ⟨x,rfl⟩
      change A (B (X (A x))) ∈ X.range
      rw [hAB]
      exact ⟨A x,rfl⟩
    · intro hy
      change A y ∈ X.range at hy
      obtain ⟨x,hx⟩ := hy
      refine ⟨B x,?_⟩
      change X x = A y at hx
      change B (X (A (B x))) = y
      rw [hAB]
      exact (congrArg (fun v : V ↦ B v) hx).trans (hBA y)
  · intro x
    change B (X (A (B (X (A x))))) = B (X (A x))
    rw [hAB,hX]

/-- Smooth trace projectors and their actual limiting projectors retain the
original exponential value and angular derivative rate through a bounded
end-constant change of gauge. -/
theorem indexConjugateProjection_traceRate
    (A B X : Bool → ℝ → Endo) (AEnd BEnd XEnd : Bool → Bool → Endo)
    (hA : ∀ i, ContDiff ℝ ∞ (A i)) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hX : ∀ i, ContDiff ℝ ∞ (X i))
    (hPlateau : ∀ b i, ∀ᶠ s in tail b, A i s = AEnd b i ∧ B i s = BEnd b i)
    {r : ℝ}
    (hRate : ∀ b i, ∃ C > (0 : ℝ), ∀ᶠ s in tail b,
      ‖X i s - XEnd b i‖ + ‖deriv (X i) s‖ ≤ C * Real.exp (-r * |s|)) :
    let Y (i : Bool) (s : ℝ) := indexConjugateProjection (A i s) (B i s) (X i s)
    let YEnd (b i : Bool) := indexConjugateProjection (AEnd b i) (BEnd b i) (XEnd b i)
    (∀ i, ContDiff ℝ ∞ (Y i)) ∧
    ∀ b i, ∃ C > (0 : ℝ), ∀ᶠ s in tail b,
      ‖Y i s - YEnd b i‖ + ‖deriv (Y i) s‖ ≤ C * Real.exp (-r * |s|) := by
  dsimp only
  let Y (i : Bool) (s : ℝ) := indexConjugateProjection (A i s) (B i s) (X i s)
  let YEnd (b i : Bool) := indexConjugateProjection (AEnd b i) (BEnd b i) (XEnd b i)
  have hY (i : Bool) : ContDiff ℝ ∞ (Y i) := (hB i).clm_comp ((hX i).clm_comp (hA i))
  refine ⟨hY,?_⟩
  intro b i
  let γ : Endo →L[ℝ] Endo :=
    (ContinuousLinearMap.compL ℝ V V V (BEnd b i)).comp
      ((ContinuousLinearMap.compL ℝ V V V).flip (AEnd b i))
  have hγ (U : Endo) : γ U = indexConjugateProjection (AEnd b i) (BEnd b i) U := rfl
  have hZ : ∀ᶠ s in tail b, Y i =ᶠ[𝓝 s] γ ∘ X i := by
    have h0 := hPlateau b i
    cases b
    · obtain ⟨a,ha⟩ := eventually_atBot.mp h0
      filter_upwards [eventually_lt_atBot a] with s hs
      filter_upwards [Iio_mem_nhds hs] with t ht
      have h := ha t ht.le
      simp only [Y,Function.comp_apply,hγ,h.1,h.2]
    · obtain ⟨a,ha⟩ := eventually_atTop.mp h0
      filter_upwards [eventually_gt_atTop a] with s hs
      filter_upwards [Ioi_mem_nhds hs] with t ht
      have h := ha t ht.le
      simp only [Y,Function.comp_apply,hγ,h.1,h.2]
  obtain ⟨C,hC,hCr⟩ := hRate b i
  refine ⟨(1+‖γ‖)*C,by positivity,?_⟩
  filter_upwards [hCr,hZ] with s hs he
  have hd : deriv (Y i) s = γ (deriv (X i) s) := by
    rw [he.deriv_eq]
    exact (γ.hasFDerivAt.comp_hasDerivAt s
      ((hX i).differentiable (by simp) s).hasDerivAt).deriv
  change ‖Y i s - YEnd b i‖ + ‖deriv (Y i) s‖ ≤ (1+‖γ‖)*C * Real.exp (-r * |s|)
  have hYEnd : YEnd b i = γ (XEnd b i) := rfl
  have hx : Y i s = γ (X i s) := he.eq_of_nhds
  rw [hx, hd, hYEnd, ← map_sub]
  calc
    _ ≤ ‖γ‖ * ‖X i s - XEnd b i‖ + ‖γ‖ * ‖deriv (X i) s‖ :=
      add_le_add (γ.le_opNorm _) (γ.le_opNorm _)
    _ = ‖γ‖ * (‖X i s - XEnd b i‖ + ‖deriv (X i) s‖) := by ring
    _ ≤ (1+‖γ‖)*C * Real.exp (-r * |s|) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith : ‖γ‖ ≤ 1 + ‖γ‖) hs (by positivity) (by positivity)

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.indexConjugateProjection_traceRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.indexConjugateProjection_traceRate

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.indexConjugateProjection_range_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.indexConjugateProjection_range_idempotent
