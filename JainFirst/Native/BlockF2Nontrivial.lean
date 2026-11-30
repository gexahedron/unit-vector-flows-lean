module

public import JainFirst.Native.BlockF2Morrey
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all TauCeti.Analysis.Sobolev.Strip.Jet
import all Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Non-vacuity of the actual block strip completion

A compact smooth bump strictly inside the strip is an actual nonzero core
section for every curved plane assignment. Thus the completed source used in
the V2 realizations is nontrivial, with no analytic or chart premise.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open NativeInterface.V2

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every actual V2 growing block completion contains a nonzero compact core section,
independently of its possibly curved boundary planes. -/
theorem stripW1p_nontrivial (δ : ℝ) (hδ : 0 ≤ δ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates) :
    Nontrivial (StripW1p δ planes 4) := by
  obtain ⟨e, he⟩ := exists_ne (0 : CornerCoordinates)
  let center : ℝ × ℝ := (0, 1 / 2)
  let b : ContDiffBump center := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ξ : ℝ × ℝ → CornerCoordinates := fun z ↦ b z • e
  have hξ : ContDiff ℝ ∞ ξ := b.contDiff.smul contDiff_const
  have hsupp : HasCompactSupport ξ := b.hasCompactSupport.smul_right
  have hside (s : ℝ) (c : ℝ) (hc : c = 0 ∨ c = 1) : b (s, c) = 0 := by
    apply b.zero_of_le_dist
    change (1 : ℝ) / 4 ≤ dist (s, c) (0, 1 / 2)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rcases hc with rfl | rfl <;> norm_num
  have hplanes (s : ℝ) : ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
    simp only [ξ, hside s 0 (Or.inl rfl), hside s 1 (Or.inr rfl), zero_smul]
    exact ⟨(planes false s).zero_mem, (planes true s).zero_mem⟩
  let field := fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|) • TauCeti.StripSobolev.jet ξ z
  have hfield : Continuous field :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).smul
      (TauCeti.StripSobolev.continuous_jet (hξ.of_le (by simp)))
  have hj : HasCompactSupport (TauCeti.StripSobolev.jet ξ) := by
    have hs := HasCompactSupport.fderiv_apply (𝕜 := ℝ) hsupp (1, 0)
    have ht := HasCompactSupport.fderiv_apply (𝕜 := ℝ) hsupp (0, 1)
    have hv := hasCompactSupport_iff_eventuallyEq.mp hsupp
    rw [hasCompactSupport_iff_eventuallyEq] at hs ht ⊢
    filter_upwards [hv, hs, ht] with z hz hs ht
    exact Prod.ext hz (Prod.ext hs ht)
  have hfieldc : HasCompactSupport field :=
    HasCompactSupport.smul_left (f := fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|)) hj
  have hm : MemLp field 4 (volume.restrict Floer.openStrip) :=
    hfield.memLp_of_hasCompactSupport hfieldc
  let raw := hm.toLp field
  have hreal : (raw : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ := by
    filter_upwards [hm.coeFn_toLp,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hzin
    rw [hz]
    have hn : Floer.closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hzin)
        (fun _ hw ↦ Ioo_subset_Icc_self hw)
    simp only [field, stripJet, TauCeti.StripSobolev.jet_apply,
      fderivWithin_of_mem_nhds hn]
  have hraw : raw ∈ StripW1p δ planes 4 := Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨ξ, hξ.contDiffOn, hsupp, hplanes, hreal⟩)
  let v : StripW1p δ planes 4 := ⟨raw, hraw⟩
  apply nontrivial_of_ne v 0
  intro hz
  have hr₀ : raw = 0 := congrArg Subtype.val hz
  have hzero := hreal
  rw [hr₀] at hzero
  have hall := strip_smooth_value_eq_zero hδ (hξ.of_le (by simp)).contDiffOn hzero
  have hp := hall (show center ∈ Floer.closedStrip by norm_num [center, Floer.closedStrip])
  have hb : b center = 1 := b.one_of_mem_closedBall (by simp [b])
  exact he (by simpa only [ξ, hb, one_smul, Pi.zero_apply] using hp)

end JainFirst.Native.Slice.Block
