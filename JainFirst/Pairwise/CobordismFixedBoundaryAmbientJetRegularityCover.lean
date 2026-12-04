module

public import JainFirst.Pairwise.CobordismFixedBoundaryCountableRegularityCover
public import JainFirst.Native.StripAnalysis.AmbientStripJetDifference
public import Mathlib.Topology.Baire.CompleteMetrizable
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology

/-! Regularity neighborhoods for one family combine in the existing fixed
ambient weighted jet topology. That topology also controls uniform
closed-strip distance, so no additional map coordinate is needed. -/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

variable {M A Λ : Type} [MetricSpace M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup Λ] [CompleteSpace Λ] [SecondCountableTopology Λ]

/-- For one parameter family, choose any solution type with a common ambient
anchor and weight. If every included solution has a native local regularity
neighborhood, good parameters form a dense Gδ set for all included solutions.
The assumptions require that same fixed family and all those local estimates;
they do not assert that every relevant solution has one. -/
theorem exists_cobordismFixedBoundary_denseRegularParameters_of_ambientJetCover
    {X : Type} (param : X → Λ) (m : X → C(Square, M)) (Regular : X → Prop)
    (i : M → A) (background : Point → A) (δ : ℝ) (hδ : 0 ≤ δ)
    (hSmooth : ∀ x, ContDiffOn ℝ 1 (fun z ↦ i (stripMap (m x) z) - background z) closedStrip)
    (hMem : ∀ x, MemLp (ambientStripJet i background δ (m x)) 4 μ)
    (hLocal : ∀ x : X, ∃ (r η rW : ℝ) (Bad : Set Λ), 0 < r ∧ 0 < η ∧ 0 < rW ∧
      IsClosed Bad ∧ IsNowhereDense Bad ∧ ∀ y : X,
        ‖param y - param x‖ < r → param y ∉ Bad →
        let b : Point → A := fun z ↦ i (stripMap (m y) z) - i (stripMap (m x) z)
        (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
        ∀ hb : MemLp (stripJet δ b) 4 μ, ‖hb.toLp (stripJet δ b)‖ < rW → Regular y) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧ ∀ x, param x ∈ Good → Regular x := by
  let d (x : X) (z : Point) := i (stripMap (m x) z) - background z
  let j (x : X) : Lp (A × A × A) 4 μ := (hMem x).toLp (ambientStripJet i background δ (m x))
  let c (x : X) := (param x, j x)
  let : TopologicalSpace X := TopologicalSpace.induced c inferInstance
  let : SecondCountableTopology X :=
    secondCountableTopology_induced_ambientStripJet param i background δ m hMem
  obtain ⟨C, hC, hVal⟩ := exists_ambientStripJet_controls_closedStrip_values (M := M) (A := A) δ hδ
  apply exists_cobordismFixedBoundary_denseRegularParameters_of_localCover param Regular
  intro x
  obtain ⟨r, η, εw, Bad, hr, hη, hεw, hClosed, hThin, hApply⟩ := hLocal x
  let R := min r (min εw (η / (C + 1)))
  have hC₁ : 0 < C + 1 := by linarith
  have hR : 0 < R := lt_min hr (lt_min hεw (div_pos hη hC₁))
  let U := c ⁻¹' ball (c x) R
  have hc : Continuous c := continuous_induced_dom
  have hU : IsOpen U := isOpen_ball.preimage hc
  have hx : x ∈ U := mem_ball_self hR
  refine ⟨U, hU.mem_nhds hx, Bad, hClosed, hThin, ?_⟩
  intro y hy hyBad
  change c y ∈ ball (c x) R at hy
  rw [mem_ball_iff_norm] at hy
  change ‖(param y - param x, j y - j x)‖ < R at hy
  simp only [Prod.norm_def, max_lt_iff] at hy
  have hRη : R ≤ η / (C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hRε : R ≤ εw := (min_le_right _ _).trans (min_le_left _ _)
  have hSmall (z : Point) (hz : z ∈ closedStrip) :
      ‖i (stripMap (m y) z) - i (stripMap (m x) z)‖ ≤ η := by
    have hh := hVal i background (m y) (m x) (hSmooth y) (hSmooth x) (hMem y) (hMem x) z hz
    change ‖i (stripMap (m y) z) - i (stripMap (m x) z)‖ ≤ C * ‖j y - j x‖ at hh
    refine hh.trans ((mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (norm_nonneg _)).trans ?_)
    have ht := (lt_div_iff₀ hC₁).1 (hy.2.trans_le hRη)
    simpa only [mul_comm] using ht.le
  let b : Point → A := fun z ↦ i (stripMap (m y) z) - i (stripMap (m x) z)
  have hDiff : d y - d x = b := by
    funext z
    simp only [d, b, Pi.sub_apply]
    abel
  obtain ⟨hj, hEq⟩ := exists_memLp_stripJet_sub δ 4
    (f := d y) (g := d x) (hSmooth y) (hSmooth x) (hMem y) (hMem x)
  have hh : MemLp (stripJet δ b) 4 μ := hDiff ▸ hj
  apply hApply y (hy.1.trans_le (min_le_left _ _)) hyBad hSmall hh
  have hLess : ‖hj.toLp (stripJet δ (d y - d x))‖ < εw := by
    rw [hEq]
    exact hy.2.trans_le hRε
  change ‖hh.toLp (stripJet δ b)‖ < εw
  rw [hh.toLp_congr hj (Filter.EventuallyEq.of_eq (congrArg (stripJet δ) hDiff).symm)]
  exact hLess

end JainFirst.Pairwise
