module

public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.StripTopologyCore

/-! A sequence converging in the original translation quotient lifts by
translations of EVERY original entry to compactified-map convergence.
No extraction, local Fredholm chart, or change of chord is made. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

local notation "N" => Subtype (fun w : Strip A input output ↦ Strip.Nonstationary w)

/-- Recover true longitudinal shifts on the original sequence, with
whole-square representatives converging to the specified representative. -/
theorem exists_original_shifts_of_native_quotient_tendsto
    (u : ℕ → N) (v : N)
    (h : Tendsto (fun n ↦ stripPoint A input output (u n)) atTop
      (𝓝 (stripPoint A input output v))) :
    ∃ c : ℕ → ℝ,
      Tendsto (fun n ↦ ((u n).val.longitudinalShift (c n)).map) atTop (𝓝 v.val.map) := by
  let π := stripPoint A input output
  let distAt (n : ℕ) (r : ℝ) : ℝ := dist ((u n).val.longitudinalShift r).map v.val.map
  let s (n : ℕ) : Set ℝ := range (distAt n)
  let b (n : ℕ) : ℝ := sInf (s n)
  have hne (n : ℕ) : (s n).Nonempty := range_nonempty _
  have hBound (n : ℕ) : BddBelow (s n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact dist_nonneg
  have hb₀ (n : ℕ) : 0 ≤ b n := by
    apply le_csInf (hne n)
    rintro _ ⟨r, rfl⟩
    exact dist_nonneg
  have hMaps : Continuous (fun w : N ↦ w.val.map) :=
    (continuous_induced_dom : Continuous (fun w : Strip A input output ↦ w.map)).comp
      continuous_subtype_val
  have hSmall (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, ∃ r : ℝ, distAt n r < η := by
    let B : Set N := (fun w : N ↦ w.val.map) ⁻¹' ball v.val.map η
    have hB : IsOpen B := isOpen_ball.preimage hMaps
    have hvB : v ∈ B := mem_ball_self hη
    have hπB := (isOpenMap_stripPoint A input output _ hB).mem_nhds (mem_image_of_mem π hvB)
    filter_upwards [h.eventually hπB] with n hn
    obtain ⟨w,hw,hEQ⟩ := hn
    have hRel : (stripTranslation input output).r w (u n) := Quotient.exact hEQ
    obtain ⟨r,hr⟩ := hRel
    have hm : w.val.map = ((u n).val.longitudinalShift r).map := by
      rw [Strip.longitudinalShift_map]
      apply compactStripMap_ext
      intro x t
      rw [compactStripShift_finite]
      exact hr x t
    refine ⟨r,?_⟩
    change dist w.val.map v.val.map < η at hw
    simpa only [distAt, ← hm] using hw
  have hbTop : Tendsto b atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    filter_upwards [hSmall η hη] with n hn
    obtain ⟨r, hr⟩ := hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb₀ n)]
    exact (csInf_le (hBound n) (mem_range_self r)).trans_lt hr
  let tol (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have htol (n : ℕ) : 0 < tol n := by dsimp [tol]; positivity
  have htolTop : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ r : ℝ, distAt n r < b n + tol n := by
    obtain ⟨x, ⟨r, rfl⟩, hx⟩ :=
      exists_lt_of_csInf_lt (hne n) (lt_add_of_pos_right (b n) (htol n))
    exact ⟨r,hx⟩
  choose c hc using hex
  refine ⟨c,Metric.tendsto_nhds.2 fun η hη ↦ ?_⟩
  have hBoth := hbTop.add htolTop
  rw [add_zero] at hBoth
  filter_upwards [hBoth.eventually_lt_const hη] with n hn
  exact (hc n).trans hn

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.exists_original_shifts_of_native_quotient_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.exists_original_shifts_of_native_quotient_tendsto
