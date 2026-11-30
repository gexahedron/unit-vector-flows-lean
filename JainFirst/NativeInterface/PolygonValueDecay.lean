module

public import JainFirst.NativeInterface.PolygonValueRepresentative
public import JainFirst.NativeInterface.PolygonEndValueBound

/-! Actual completed polygon displacements decay along every literal end,
with the rate of their original weighted norms. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  (D : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
  {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds D S δ)
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
  (F : Fin (n + 1) → ℂ → Submodule ℝ V)

local notation "W" => PolygonW1p S d F (p : ℝ≥0∞)
local notation "DomainSurface" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))

include hS hδ hC hp in
/-- The same actual exponential estimate holds pointwise after
completion, including at both closed transverse boundary values. -/
theorem exists_polygonValueRepresentative_end_bound
    (read : W →L[ℝ] (DomainSurface →ᵇ V))
    (hRead : ∀ (ξ : ℂ → V) (b : W), ContDiffOn ℝ ∞ ξ d.surface →
      (b.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ →
      ∀ w : d.surface, read b w = ξ w.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin (n + 1)) (q : ℝ × ℝ)
      (hHalf : q ∈ endHalfStrip (decide (i = 0))),
      (if i = 0 then q.1 ≤ -1 else 1 ≤ q.1) → ∀ b : W,
      ‖read b ⟨(D.endChart i).toFun q, (D.endChart i).mapsTo_surface hHalf⟩‖ ≤
        C * Real.exp (-δ * (|q.1| - 1)) * ‖b‖ := by
  obtain ⟨C, hEnd⟩ := exists_enorm_le_polygonEnd_weightedJet (V := V) D hS hδ hC hp
  refine ⟨C, C.property, fun i q hHalf hlen b ↦ ?_⟩
  let w : DomainSurface := ⟨(D.endChart i).toFun q, (D.endChart i).mapsTo_surface hHalf⟩
  let K : Set W := {v | ‖read v w‖ ≤ (C : ℝ) * Real.exp (-δ * (|q.1| - 1)) * ‖v‖}
  have hK : IsClosed K := isClosed_le
    (((BoundedContinuousFunction.evalCLM ℝ w).comp read).continuous.norm)
    (continuous_const.mul continuous_norm)
  let inc := polygonRepresentedInclusion S d F (p : ℝ≥0∞)
  have hs : range inc ⊆ K := by
    rintro _ ⟨c, rfl⟩
    rcases c.property with ⟨hsmooth, hraw⟩
    change ‖read c.val.2 w‖ ≤ _
    rw [hRead c.val.1 c.val.2 hsmooth hraw w]
    have hMeas := (Lp.aestronglyMeasurable c.val.2.val).congr hraw
    have hh := hEnd i (hsmooth.of_le (by simp)) hMeas q.1 q.2 hlen hHalf.2
    rw [eLpNorm_congr_ae hraw.symm, ← Lp.eNorm_def c.val.2.val] at hh
    have hfin : (C : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-δ * (|q.1| - 1))) *
        ‖c.val.2.val‖ₑ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) eNorm_ne_top
    change ‖c.val.1 ((D.endChart i).toFun (q.1, q.2))‖ ≤
      (C : ℝ) * Real.exp (-δ * (|q.1| - 1)) * ‖c.val.2.val‖
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.toReal_mono hfin hh
  exact closure_minimal hs hK (denseRange_polygonRepresentedInclusion S d F (p : ℝ≥0∞) b)

end JainFirst.NativeInterface
