module

public import JainFirst.Unconditional.FixedContinuationEnergy.Readout
public import JainFirst.StripEnergyClassFinalArea
import all JainFirst.StripEnergyClass

/-! Orientation and exact area on every compact subinterval of the
longitudinal coordinate. The transverse variable traverses the full chord. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

local notation "Inside" => Ioo (0:ℝ) 1
local notation "θ" => Real.smoothTransition

theorem stretch_strict : StrictMonoOn stretch Inside := by
  intro x hx y hy hxy
  unfold stretch
  exact sub_lt_sub (inv_strictAnti₀ (sub_pos.mpr hy.2) (sub_lt_sub_left hxy _))
    (inv_strictAnti₀ hx.1 hxy)

theorem stretch_nonneg {x : ℝ} (hx : x ∈ Inside) : 0 ≤ deriv stretch x := by
  rw [← derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)]
  exact stretch_strict.monotoneOn.derivWithin_nonneg

theorem stretch_deriv {x : ℝ} (hx : x ∈ Inside) : HasDerivAt stretch (deriv stretch x) x :=
  ((stretch_smooth hx).differentiableAt (by simp)).hasDerivAt

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem area_interval (σ : SmoothTwoForm I M) (u : C(Square,M))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (∫ z in Icc a b ×ˢ Width, planeAreaDensity σ.val (extended u) z) =
      ∫ z in Icc (stretch a) (stretch b) ×ˢ Width,
        stripSymplecticAreaDensity σ (stripMap u) z := by
  have hs : Icc a b ⊆ Inside := fun _ h ↦ ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hmono := stretch_strict.mono hs
  have hc := setIntegral_image_prod
    (f := stretch) (h := θ) (f' := deriv stretch) (h' := deriv θ)
    (A := Icc a b) (B := Width)
    measurableSet_Icc measurableSet_Icc
    (fun _ hx ↦ (stretch_deriv (hs hx)).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_smoothTransition t).hasDerivWithinAt)
    hmono.injOn smoothTransition_strictMonoOn.injOn (stripSymplecticAreaDensity σ (stripMap u))
  rw [image_Icc_of_monotoneOn hab
      (fun _ hx ↦ (stretch_smooth (hs hx)).continuousAt.continuousWithinAt) hmono.monotoneOn,
    image_Icc_of_monotoneOn zero_le_one Real.smoothTransition.continuous.continuousOn
      smoothTransition_strictMonoOn.monotoneOn,
    Real.smoothTransition.zero,Real.smoothTransition.one] at hc
  rw [hc]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
  have hx := hs hz.1
  have he : extended u =ᶠ[𝓝 z] fun w ↦ stripMap u (stretch w.1,θ w.2) := by
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx)] with p hp
    simp only [extended,stripMap,lengthAt_middle (show p.1 ∈ Inside from hp)]
  rw [show S = (univ : Set ℝ) ×ˢ Width by ext p; simp] at hu
  rw [planeAreaDensity_eq_of_eventuallyEq_prod (φ := σ.val)
    (Ω := (univ : Set ℝ) ×ˢ Width) (k := stripMap u) (f := stretch) (h := θ) he
    ((hu.mdifferentiableOn (by simp)) _ ⟨mem_univ _,theta_mem _⟩)
    (fun _ ↦ ⟨mem_univ _,theta_mem _⟩) (stretch_deriv hx) (hasDerivAt_smoothTransition z.2),
    abs_of_nonneg (mul_nonneg (stretch_nonneg hx) (deriv_smoothTransition_nonneg _))]
  rfl

end JainFirst.Unconditional.FixedContinuationEnergy
