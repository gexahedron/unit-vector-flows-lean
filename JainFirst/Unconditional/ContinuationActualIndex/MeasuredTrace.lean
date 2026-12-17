module

public import JainFirst.Pairwise.MixedStageCobordismRelativeMeasuredProjection

/-! The exact normalized real trace planes are measured in the one fixed
complex reference's Euclidean coordinates for the already formalized
native constant-principal capping theorem. No changing model norm or
reselection of trace planes occurs. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

/-- Orthogonalizing the normalized projection keeps its exact physical
range, end limits and exponential first-order decay in the fixed reference
measurement. The ranks are forced by Lagrangianity. -/
theorem exists_normalizedMeasuredTraceProjection
    (σ : SymplecticForm V) (P : Planes) (Q : Bool → Bool → Submodule ℝ V)
    (hP : ∀ b s, σ.IsLagrangian (P b s)) (hQ : ∀ d b, σ.IsLagrangian (Q d b))
    (A : Bool → ℝ → Endo) (B : Bool → Bool → Endo)
    (hA : ∀ b, ContDiff ℝ ∞ (A b))
    (hRanges : ∀ b s, (A b s).range = P b s)
    (hEndRange : ∀ d b, (B d b).range = Q d b)
    (hB : ∀ d b x, B d b (B d b x) = B d b x)
    {r : ℝ} (hr : 0 < r)
    (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖A b s - B d b‖ + ‖deriv (A b) s‖ ≤ C * Real.exp (-r * |s|))
    (e : V ≃L[ℝ] Y) :
    let P' (b : Bool) (s : ℝ) := (P b s).map e.toLinearMap
    let Q' (d b : Bool) := (Q d b).map e.toLinearMap
    (∀ b, ContDiff ℝ ∞ (fun s ↦ (P' b s).starProjection)) ∧
      ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
        ‖(P' b s).starProjection - (Q' d b).starProjection‖ +
          ‖deriv (fun z ↦ (P' b z).starProjection) s‖ ≤ C * Real.exp (-r * |s|) := by
  let P' (b : Bool) (s : ℝ) := (P b s).map e.toLinearMap
  let Q' (d b : Bool) := (Q d b).map e.toLinearMap
  have hGet (d b : Bool) :
      ContDiff ℝ ∞ (fun s ↦ (P' b s).starProjection) ∧
        ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
          ‖(P' b s).starProjection - (Q' d b).starProjection‖ +
            ‖deriv (fun z ↦ (P' b z).starProjection) s‖ ≤ C * Real.exp (-r * |s|) := by
    obtain ⟨C,hC,hEnd⟩ := hRate d b
    have hRank (s : ℝ) : Module.finrank ℝ (A b s).range = Module.finrank ℝ (B d b).range := by
      rw [hRanges,hEndRange]
      have h₁ := (hP b s).two_mul_finrank
      have h₂ := (hQ d b).two_mul_finrank
      omega
    have hId : ∀ x ∈ (B d b).range, B d b x = x := by
      rintro x ⟨y,rfl⟩
      exact hB d b y
    have habs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have he := Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))
    have h := exists_mixedStageCobordismRelativeMeasuredProjectionTail e
      (A b) (B d b) (hA b) hId hRank d he hC hEnd
    have hZ : (fun s ↦ ((A b s).range.map e.toLinearMap).starProjection) =
        (fun s ↦ (P' b s).starProjection) := funext fun s ↦
      congrArg (fun L : Submodule ℝ Y ↦ L.starProjection)
        (congrArg (fun L : Submodule ℝ V ↦ L.map e.toLinearMap) (hRanges b s))
    have hZE : ((B d b).range.map e.toLinearMap).starProjection = (Q' d b).starProjection :=
      congrArg (fun L : Submodule ℝ Y ↦ L.starProjection)
        (congrArg (fun L : Submodule ℝ V ↦ L.map e.toLinearMap) (hEndRange d b))
    rcases h with ⟨hSmooth,hDecay⟩
    refine ⟨hZ ▸ hSmooth,?_⟩
    obtain ⟨C',hC',hEnd'⟩ := hDecay
    refine ⟨C',hC',?_⟩
    filter_upwards [hEnd'] with s hs
    rw [← congrFun hZ s, ← hZE, ← hZ]
    simpa only [Function.comp_apply] using hs
  exact ⟨fun b ↦ (hGet false b).1,fun d b ↦ (hGet d b).2⟩

end JainFirst.Unconditional.ContinuationActualIndex

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_normalizedMeasuredTraceProjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.exists_normalizedMeasuredTraceProjection
