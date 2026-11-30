module

public import JainFirst.NativeInterface.PolygonBodyPullbackComposition
public import JainFirst.NativeInterface.PolygonBodyValueRellich

/-! Pass the exact pointwise body symbol cancellation to the completed
commutator. The same substitution applies to both orientations of a chart. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface.PolygonBodyLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Jet" V:max => (V × V × V)

variable {α β X Y V W : Type} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure α} {ν : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A literal localized jet commutator is compact when the principal rows
cancel and the remaining weighted value operation is a compact guarded read
or write. The source and model carriers keep their original completed norms. -/
theorem isCompactOperator_localizedJetCommutator {U : Set α} (hU : MeasurableSet U)
    (g : α → β) (hQ : QuasiMeasurePreserving g (μ.restrict U) ν)
    (D : X →L[ℝ] Lp V p ν) (M : Y →L[ℝ] Lp W p μ)
    (R : X →L[ℝ] Y) (T : Lp V p ν →L[ℝ] Lp W p μ)
    (xjet : X → β → Jet V) (yjet : Y → α → Jet W)
    (drow : β → Jet V →L[ℝ] V) (mrow : α → Jet W →L[ℝ] W)
    (rjet : α → Jet V →L[ℝ] Jet W) (trow : α → V →L[ℝ] W)
    (hD : ∀ x, (D x : β → V) =ᵐ[ν] fun z ↦ drow z (xjet x z))
    (hM : ∀ y, (M y : α → W) =ᵐ[μ] fun q ↦ mrow q (yjet y q))
    (hR : ∀ x, yjet (R x) =ᵐ[μ] U.indicator (fun q ↦ rjet q (xjet x (g q))))
    (hT : ∀ v, (T v : α → W) =ᵐ[μ] U.indicator (fun q ↦ trow q (v (g q))))
    (C : α → V →L[ℝ] W)
    (hC : ∀ q ∈ U, ∀ j, mrow q (rjet q j) - trow q (drow (g q) j) = C q j.1)
    (L : X →L[ℝ] Lp W p μ) (hL : IsCompactOperator L)
    (hLVal : ∀ x, (L x : α → W) =ᵐ[μ] U.indicator (fun q ↦ C q (xjet x (g q)).1)) :
    IsCompactOperator (M.comp R - T.comp D) := by
  have hEq : M.comp R - T.comp D = L := by
    ext1 x
    apply Lp.ext
    have hd : (fun q ↦ trow q (D x (g q))) =ᵐ[μ.restrict U]
        fun q ↦ trow q (drow (g q) (xjet x (g q))) :=
      (hQ.tendsto_ae.eventually (hD x)).mono fun q hq ↦ congrArg (trow q) hq
    have hd' := (ae_eq_restrict_iff_indicator_ae_eq₀ hU.nullMeasurableSet).1 hd
    filter_upwards [Lp.coeFn_sub (M (R x)) (T (D x)),hM (R x),hR x,hT (D x),hd',hLVal x]
      with q hsub hm hr ht hdq hl
    change (M (R x) - T (D x)) q = L x q
    rw [hsub,Pi.sub_apply,hm,hr,ht,hdq,hl]
    by_cases hq : q ∈ U
    · simpa only [indicator_of_mem hq] using hC q hq (xjet x (g q))
    · simp only [indicator_of_notMem hq,map_zero,sub_zero]
  rw [hEq]
  exact hL

end JainFirst.NativeInterface.PolygonBodyLocalization
