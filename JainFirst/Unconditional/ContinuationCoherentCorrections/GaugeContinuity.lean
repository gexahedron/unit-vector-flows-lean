module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Continuity
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators

/-!
# Continuation correction continuity in the actual weighted source gauges

The original gauge family supplies the norm-continuous raw-jet readers and
the local bound for its inverse operators.  These are conclusions here,
not extra assumptions imposed on the continuation construction.  The
parameter map permits restriction to the original later-neck ray and to
the original phase-continuity neighbourhood.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {α : Type*} [TopologicalSpace α]
  {planes : α → Bool → ℝ → Submodule ℝ V} {a : α}
  (G : ContinuousWeightedSourceGaugeFamily planes a)
  {δ : ℝ} (hδ : 0 ≤ δ)

/-- The same ambient inverse controls the norm of the original restricted
source inverse, with the original weight unchanged. -/
theorem sourceGauge_inverse_norm_le (p : G.neighborhood) :
    ‖((G.gauge p).sourceEquiv δ hδ 4).symm.toContinuousLinearMap‖ ≤
      ‖G.inverseAmbient 4 p‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := DFunLike.congr_fun (G.sourceEquiv_inverseAmbient p δ hδ 4) v
  change (((G.gauge p).sourceEquiv δ hδ 4).symm v : Lp (V × V × V) 4 ν) =
    G.inverseAmbient 4 p (v : Lp (V × V × V) 4 ν) at h
  change ‖(((G.gauge p).sourceEquiv δ hδ 4).symm v : Lp (V × V × V) 4 ν)‖ ≤ _
  rw [h]
  exact (G.inverseAmbient 4 p).le_opNorm (v : Lp (V × V × V) 4 ν)

/-- On every restricted parameter neighbourhood the actual weighted
gauges carry the constructed slice zeros continuously at the base point.
Only the original pulled phase and the original equation at the actual
regional zero need continuity inputs. -/
theorem continuousAt_sourceGauge_zero
    {P : Type*} [TopologicalSpace P] {p₀ : P}
    (j : P → G.neighborhood) (hj : Continuous j)
    (f : ∀ p : P, StripW1p δ (planes (j p).val) 4 → StripLp (E := V) 4)
    (D : ∀ p : P, StripW1p δ (planes (j p).val) 4 →L[ℝ] StripLp (E := V) 4)
    (Q : ∀ p : P, StripLp (E := V) 4 →L[ℝ] StripW1p δ (planes (j p).val) 4)
    (phase : ∀ p : P, StripW1p δ (planes (j p).val) 4 →L[ℝ] ℝ)
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ _)
    (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ u ∈ closedBall (0 : StripW1p δ (planes (j p).val) 4) r,
      ∀ v ∈ closedBall (0 : StripW1p δ (planes (j p).val) 4) r,
      ‖remainder (f p) (D p) u - remainder (f p) (D p) v‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    (hsmall : 4 * B * C * r ≤ 1)
    (hRange : ∀ p, (Q p).range = (phase p).ker)
    (hPhase : ContinuousAt (fun p ↦ (phase p).comp
      ((G.gauge (j p)).sourceEquiv δ hδ 4).toContinuousLinearMap) p₀)
    (hPhase_ne : phase p₀ ≠ 0)
    (x : ∀ p : P, StripW1p δ (planes (j p).val) 4)
    (hx : ∀ p, x p ∈ closedBall (0 : StripW1p δ (planes (j p).val) 4) r ∧
      phase p (x p) = 0 ∧ f p (x p) = 0)
    (hx₀ : ‖x p₀‖ < r)
    (hf : ContinuousAt
      (fun q : P × StripW1p δ (planes a) 4 ↦
        f q.1 ((G.gauge (j q.1)).sourceEquiv δ hδ 4 q.2))
      (p₀, ((G.gauge (j p₀)).sourceEquiv δ hδ 4).symm (x p₀))) :
    ContinuousAt
      (fun p ↦ ((G.gauge (j p)).sourceEquiv δ hδ 4).symm (x p)) p₀ := by
  let g := fun p : P ↦ (G.gauge (j p)).sourceEquiv δ hδ 4
  let reader := fun p : P ↦ (StripW1p δ (planes (j p).val) 4).subtypeL.comp
    (g p).toContinuousLinearMap
  have hreader : ∀ p w, ‖g p w‖ = ‖reader p w‖ := fun _ _ ↦ rfl
  have hreaderc : Continuous reader :=
    (G.continuous_sourceEquiv_reader δ hδ 4).comp hj
  have hInv : ∀ᶠ p in 𝓝 p₀,
      ‖(g p).symm.toContinuousLinearMap‖ ≤ ‖G.inverseAmbient 4 (j p₀)‖ + 1 := by
    have hc := (((G.continuous_ambient 4).2.comp hj).norm).continuousAt (x := p₀)
    filter_upwards [hc.eventually (gt_mem_nhds
      (lt_add_one ‖G.inverseAmbient 4 (j p₀)‖))] with p hp
    exact (sourceGauge_inverse_norm_le G hδ (j p)).trans hp.le
  exact continuousAt_carried_zero g reader hreader hreaderc.continuousAt hInv
    f D Q phase hB hC hDQ hQ hquadratic hsmall hRange hPhase hPhase_ne x hx hx₀ hf

end JainFirst.Unconditional.ContinuationCoherentCorrections
