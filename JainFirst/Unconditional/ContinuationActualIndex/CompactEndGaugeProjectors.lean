module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces

/-! The normalized trace projections keep the same exponential rate on each signed tail. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "edge" b => (ite (b = true) (1 : ℝ) 0)

theorem edge_mem (b : Bool) : (edge b) ∈ Width := by cases b <;> simp

/-- Transport the two actual projection paths and their limits by the same based gauge. -/
theorem exists_projectors (g : Bool → ℝ → V ≃L[ℝ] V)
    (hzero : ∀ d, g d 0 = ContinuousLinearEquiv.refl ℝ V)
    (hg : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).toContinuousLinearMap) Width)
    (hi : ∀ d, ContDiffOn ℝ ∞ (fun t ↦ (g d t).symm.toContinuousLinearMap) Width)
    (P : Planes) (Q : Bool → Bool → Submodule ℝ V)
    (X : Bool → ℝ → Endo) (XEnd : Bool → Bool → Endo)
    (hX : ∀ b, ContDiff ℝ ∞ (X b))
    (hP : ∀ b s, (X b s).range = P b s)
    (hQ : ∀ d b, (XEnd d b).range = Q d b)
    (hId : ∀ b s x, X b s (X b s x) = X b s x)
    (hEndId : ∀ d b x, XEnd d b (XEnd d b x) = XEnd d b x)
    {r : ℝ} (hRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖X b s - XEnd d b‖ + ‖deriv (X b) s‖ ≤ C * Real.exp (-r * |s|)) :
    ∃ (Y : Bool → ℝ → Endo) (YEnd : Bool → Bool → Endo),
      (∀ b s, (Y b s).range = traces g P b s) ∧ (∀ d b, (YEnd d b).range = ends g Q d b) ∧
      (∀ b s x, Y b s (Y b s x) = Y b s x) ∧
      (∀ d b x, YEnd d b (YEnd d b x) = YEnd d b x) ∧
      (∀ b, ContDiff ℝ ∞ (Y b)) ∧
      ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
        ‖Y b s - YEnd d b‖ + ‖deriv (Y b) s‖ ≤ C * Real.exp (-r * |s|) := by
  let A (b : Bool) (s : ℝ) := map g (s,edge b)
  let B (b : Bool) (s : ℝ) := invMap g (s,edge b)
  let AE (d b : Bool) := (g d (edge b)).toContinuousLinearMap
  let BE (d b : Bool) := (g d (edge b)).symm.toContinuousLinearMap
  let Y (b : Bool) (s : ℝ) := indexConjugateProjection (A b s) (B b s) (X b s)
  let YE (d b : Bool) := indexConjugateProjection (AE d b) (BE d b) (XEnd d b)
  have hA (b : Bool) : ContDiff ℝ ∞ (A b) :=
    (map_contDiffOn g hg).comp_contDiff (contDiff_id.prodMk (contDiff_const (c := edge b)))
      (fun _ ↦ edge_mem b)
  have hB (b : Bool) : ContDiff ℝ ∞ (B b) :=
    (invMap_contDiffOn g hi).comp_contDiff (contDiff_id.prodMk (contDiff_const (c := edge b)))
      (fun _ ↦ edge_mem b)
  have hR (d b : Bool) : ∀ᶠ s in tail d, A b s = AE d b ∧ B b s = BE d b := by
    filter_upwards [on_tails g hzero d] with s hs
    simp [A,B,AE,BE,map,invMap,hs]
  have hv (b : Bool) (s : ℝ) := indexConjugateProjection_range_idempotent
    (A b s) (B b s) (X b s) (map_invMap g _) (invMap_map g _) (hId b s)
  have hve (d b : Bool) := indexConjugateProjection_range_idempotent
    (AE d b) (BE d b) (XEnd d b)
    (g d (edge b)).apply_symm_apply (g d (edge b)).symm_apply_apply (hEndId d b)
  obtain ⟨hs,hd⟩ := indexConjugateProjection_traceRate A B X AE BE XEnd hA hB hX hR hRate
  refine ⟨Y,YE,?_,?_,fun b s ↦ (hv b s).2,fun d b ↦ (hve d b).2,hs,hd⟩
  · intro b s
    exact (hv b s).1.trans (congrArg (fun L : Submodule ℝ V ↦ L.comap (A b s).toLinearMap) (hP b s))
  · intro d b
    exact (hve d b).1.trans (congrArg (fun L : Submodule ℝ V ↦ L.comap (AE d b).toLinearMap) (hQ d b))

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
