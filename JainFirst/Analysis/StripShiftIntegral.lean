module

public import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A compactly supported strip integral along physical shifts

Move the longitudinal shift from the continuous map to the smooth
integrating kernel. The phase and its shift derivative then depend
continuously on the map through its point values.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)

variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace Y]

/-- The phase obtained by evaluating a continuous map after a physical shift. -/
@[expose] def stripShiftIntegral (K : Point × A → ℝ) (e : Point) (v : Point → A) (r : ℝ) : ℝ :=
  ∫ z, K (z, v (z + r • e))

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
/-- Lebesgue translation invariance transfers the shift to the fixed kernel. -/
theorem stripShiftIntegral_eq (K : Point × A → ℝ) (e : Point) (v : Point → A) (r : ℝ) :
    stripShiftIntegral K e v r = ∫ z, K (z - r • e, v z) := by
  have : (volume : Measure Point).IsAddRightInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddRightInvariant
    infer_instance
  rw [← integral_add_right_eq_self (μ := volume) (fun z ↦ K (z - r • e, v z)) (r • e)]
  simp only [stripShiftIntegral, add_sub_cancel_right]

/-- A smooth scalar kernel supported in a fixed compact set in the strip
variable has a jointly continuous phase and shift derivative for any
jointly continuous family of maps. -/
theorem stripShiftIntegral_hasDerivAt_continuous (K : Point × A → ℝ)
    (hK : ContDiff ℝ 1 K) {C : Set Point} (hC : IsCompact C)
    (hKs : ∀ z a, z ∉ C → K (z, a) = 0) (e : Point)
    (v : Y → Point → A) (hv : Continuous (uncurry v)) :
    Continuous (fun p : ℝ × Y ↦ stripShiftIntegral K e (v p.2) p.1) ∧
    Continuous (fun p : ℝ × Y ↦ ∫ z, fderiv ℝ K (z - p.1 • e, v p.2 z) (-e, 0)) ∧
    ∀ r y, HasDerivAt (stripShiftIntegral K e (v y))
      (∫ z, fderiv ℝ K (z - r • e, v y z) (-e, 0)) r := by
  let D (p : ℝ × Y) (z : Point) := K (z - p.1 • e, v p.2 z)
  let D₁ (p : ℝ × Y) (z : Point) := fderiv ℝ K (z - p.1 • e, v p.2 z) (-e, 0)
  have heval : Continuous (fun p : (ℝ × Y) × Point ↦ (p.2 - p.1.1 • e, v p.1.2 p.2)) :=
    (continuous_snd.sub (continuous_fst.fst.smul continuous_const)).prodMk
      (hv.comp (continuous_fst.snd.prodMk continuous_snd))
  have hD : Continuous (uncurry D) := hK.continuous.comp heval
  have hD₁ : Continuous (uncurry D₁) :=
    ((hK.continuous_fderiv (by simp)).comp heval).clm_apply continuous_const
  have htsupp : tsupport K ⊆ C ×ˢ (univ : Set A) :=
    (hC.isClosed.prod isClosed_univ).closure_subset_iff.2
      (support_subset_iff'.2 fun p hp ↦ hKs p.1 p.2 (fun hc ↦ hp ⟨hc, mem_univ _⟩))
  have hD₁z (p : ℝ × Y) (z : Point) (hz : z - p.1 • e ∉ C) : D₁ p z = 0 := by
    dsimp only [D₁]
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (htsupp h).1), zero_apply]
  have hShift (r₀ : ℝ) : ∃ C' : Set Point, IsCompact C' ∧
      ∀ r ∈ ball r₀ 1, ∀ z ∉ C', z - r • e ∉ C := by
    let addShift : Point × ℝ → Point := fun p ↦ p.1 + p.2 • e
    let C' := addShift '' (C ×ˢ closedBall r₀ 1)
    refine ⟨C', (hC.prod (isCompact_closedBall r₀ 1)).image (continuous_fst.add
      (continuous_snd.smul continuous_const)), fun r hr z hz hc ↦ hz ?_⟩
    exact ⟨(z - r • e, r), ⟨hc, ball_subset_closedBall hr⟩, sub_add_cancel _ _⟩
  have hIntegral (H : (ℝ × Y) → Point → ℝ) (hH : Continuous (uncurry H))
      (hHz : ∀ p z, z - p.1 • e ∉ C → H p z = 0) :
      Continuous (fun p ↦ ∫ z, H p z) := by
    apply continuous_iff_continuousAt.2
    intro p
    obtain ⟨C', hc', hC'⟩ := hShift p.1
    let U := ball p.1 1 ×ˢ (univ : Set Y)
    have ho : IsOpen U := isOpen_ball.prod isOpen_univ
    have hp : p ∈ U := ⟨mem_ball_self one_pos, mem_univ _⟩
    exact (continuousOn_integral_of_compact_support (μ := volume) (s := U) hc'
      hH.continuousOn (fun q z hq hz ↦ hHz q z (hC' q.1 hq.1 z hz))).continuousAt (ho.mem_nhds hp)
  have hp (r : ℝ) (y : Y) (z : Point) : HasDerivAt (fun a ↦ D (a, y) z) (D₁ (r, y) z) r := by
    let L := (1 : ℝ →L[ℝ] ℝ).smulRight ((-e, 0) : Point × A)
    have he (a : ℝ) : (z, v y z) + L a = (z - a • e, v y z) := by simp [L, sub_eq_add_neg]
    have hl : HasFDerivAt (fun a ↦ (z - a • e, v y z)) L r :=
      (L.hasFDerivAt.const_add (z, v y z)).congr_of_eventuallyEq (Eventually.of_forall fun a ↦ (he a).symm)
    simpa [D, D₁, L, comp_def] using ((hK.differentiable (by simp) _).hasFDerivAt.comp r hl).hasDerivAt
  refine ⟨?_, hIntegral D₁ hD₁ hD₁z, fun r y ↦ ?_⟩
  · simpa only [stripShiftIntegral_eq] using hIntegral D hD (fun p z hz ↦ hKs _ _ hz)
  · obtain ⟨C', hc', hC'⟩ := hShift r
    have hLift : Continuous (fun p : ℝ × Point ↦ ((p.1, y), p.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    have hD' : ∀ a ∈ ball r 1, Continuous (fun z ↦ D (a, y) z) := fun a _ ↦
      hD.comp (continuous_const.prodMk continuous_id)
    have hm : ContinuousOn (uncurry (fun a z ↦ D₁ (a, y) z)) (ball r 1 ×ˢ univ) :=
      (hD₁.comp hLift).continuousOn
    have hresult := hasDerivAt_integral_of_compact_support (μ := volume)
      (Metric.ball_mem_nhds r one_pos) hc' hD' hm (fun a _ z ↦ hp a y z)
      (fun a ha z hz ↦ hKs _ _ (hC' a ha z hz))
    have heq : stripShiftIntegral K e (v y) = fun a ↦ ∫ z, D (a, y) z :=
      funext fun a ↦ stripShiftIntegral_eq K e (v y) a
    rw [heq]
    exact hresult

end JainFirst.Analysis

