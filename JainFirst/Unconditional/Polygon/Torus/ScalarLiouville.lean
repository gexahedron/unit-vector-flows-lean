module

public import JainFirst.Native.StripAnalysis.StripScalarAdjointModes
public import JainFirst.Native.StripAnalysis.StripScalarWeakTrajectory
public import JainFirst.Native.StripAnalysis.StripModalWindowBounds
public import JainFirst.Native.StripAnalysis.StripConstantAngleInverse
public import JainFirst.Native.StripAnalysis.StripScalarDualPair
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-!
# Two scalar annihilator lemmas for the torus strip regularity (gate2-torus)

The analytic core of the torus strip regularity input is a weak pairing argument; it reduces to
two statements about conjugate-exponent (`L^{4/3}`) annihilators of flat scalar strip operators on
the literal growing-weight `W¹⁴` completions:

* `eq_zero_of_annihilates_scalarStripOperator_const`: for a constant potential `a ∈ (0, π)`, an
  `L^{4/3}` function annihilating the range of `∂ₛ + i∂ₜ + a` (real lines on both edges) at weight
  `0` vanishes. Each transverse mode of an annihilator solves `m' = (πk + a) m` weakly, so it is
  `C e^{(πk + a)s}`, unbounded at one end because `a ∉ πℤ`; an `L^{4/3}` field has no such mode.
* `eq_zero_of_annihilates_scalarStripAngled_const`: for a constant angle `θ` and a weight `δ` inside
  the modal gap (`δ < |πk + θ|` for every `k`), an `L^{4/3}` function annihilating the range of the
  constant angled operator `∂ₛ + J∂ₜ` vanishes, since that operator is invertible.

Also `eq_zero_of_stripCore`: a continuous functional on a strip completion vanishing on the
smooth core vanishes.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal RealInnerProductSpace Topology

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "pDual" => ENNReal.ofReal (4 / 3)
local notation "J" => scalarStripComplexStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ pDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

/-- A continuous functional on a strip completion that vanishes on the smooth core vanishes. -/
theorem eq_zero_of_stripCore {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : StripW1p δ planes p →L[ℝ] ℝ)
    (h : ∀ (a : Lp (V × V × V) p μStrip) (ha : a ∈ stripCore δ planes p),
      f ⟨a, Submodule.le_topologicalClosure _ (Submodule.subset_span ha)⟩ = 0)
    (x : StripW1p δ planes p) : f x = 0 := by
  let W := StripW1p δ planes p
  let S : Submodule ℝ (Lp (V × V × V) p μStrip) := (LinearMap.ker f.toLinearMap).map W.subtype
  have hW : IsClosed (W : Set (Lp (V × V × V) p μStrip)) := Submodule.isClosed_topologicalClosure _
  have hS : IsClosed (S : Set (Lp (V × V × V) p μStrip)) := by
    have hker : IsClosed ((LinearMap.ker f.toLinearMap : Submodule ℝ W) : Set W) := f.isClosed_ker
    have himg := hW.isClosedMap_subtype_val _ hker
    convert himg using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hspan : Submodule.span ℝ (stripCore δ planes p) ≤ S := by
    apply Submodule.span_le.2
    intro a ha
    exact ⟨⟨a, Submodule.le_topologicalClosure _ (Submodule.subset_span ha)⟩, h a ha, rfl⟩
  obtain ⟨y, hy, hyx⟩ := (Submodule.topologicalClosure_minimal _ hspan hS) x.property
  have hxy : y = x := Subtype.ext hyx
  rw [← hxy]
  exact hy

/-- `πk + a ≠ 0` for `0 < a < π`. -/
theorem scalarStripModeRate_add_ne_zero {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi) (k : ℤ) :
    scalarStripModeRate k + a ≠ 0 := by
  unfold scalarStripModeRate
  rcases le_or_gt 0 k with hk | hk
  · have : (0 : ℝ) ≤ Real.pi * (k : ℝ) := mul_nonneg Real.pi_pos.le (by exact_mod_cast hk)
    linarith
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have : Real.pi * (k : ℝ) ≤ -Real.pi := by nlinarith [Real.pi_pos]
    linarith

/-- **Flat modal Liouville lemma.** For a constant potential `a ∈ (0, π)`, an `L^{4/3}` annihilator
of the weight-zero operator `∂ₛ + i∂ₜ + a` with real lines on both edges vanishes. -/
theorem eq_zero_of_annihilates_scalarStripOperator_const {a : ℝ} (ha : 0 < a) (haπ : a < Real.pi)
    (η : Lp ℂ pDual μStrip)
    (hAnn : ∀ x : StripW1p 0 scalarStripRealPlanes 4,
      (∫ z, ⟪η z, scalarStripOperator (BoundedContinuousFunction.const ℝ a) 0 4 x z⟫ ∂μStrip) = 0) :
    η = 0 := by
  have hp : (1 : ℝ≥0∞) ≤ pDual := Fact.out
  have hmode : ∀ k : ℤ, scalarStripModeSlice k η =ᵐ[(volume : Measure ℝ)] 0 := by
    intro k
    let r : ℝ := scalarStripModeRate k + a
    have hw := scalarStripAnnihilator_mode_weak (BoundedContinuousFunction.const ℝ a) 0 η hAnn k
    obtain ⟨c, hc⟩ := exists_ae_eq_scalarTrajectory_of_weak (scalarStripModeSlice k η)
      (fun s ↦ -(r * s)) (fun _ ↦ -r)
      (locallyIntegrable_scalarStripModeSlice hp (Lp.memLp η) k) (by fun_prop)
      (fun s ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ r * s) r s := by
          simpa using (hasDerivAt_id s).const_mul r
        exact h1.neg)
      (fun φ hφ hφC ↦ by
        have h := hw φ hφ hφC
        simp only [BoundedContinuousFunction.const_apply, zero_mul, Real.exp_zero, one_mul] at h
        convert h using 3 with s
        ring)
    have hc' : scalarStripModeSlice k η =ᵐ[volume] fun s ↦ Real.exp (r * s) * c := by
      filter_upwards [hc] with s hs
      rw [hs, neg_neg]
    have hr : r ≠ 0 := scalarStripModeRate_add_ne_zero ha haπ k
    have hgrowth : Tendsto (fun s : ℝ ↦ r * s) atBot atTop ∨
        Tendsto (fun s : ℝ ↦ r * s) atTop atTop := by
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · exact Or.inl (tendsto_id.const_mul_atBot_of_neg hneg)
      · exact Or.inr (tendsto_id.const_mul_atTop hpos)
    have hc0 : c = 0 :=
      scalarStripModeSlice_coeff_eq_zero_of_growth hp (Lp.memLp η) k hc' hgrowth
    filter_upwards [hc'] with s hs
    rw [hs, hc0, mul_zero, Pi.zero_apply]
  apply Lp.ext
  exact (ae_eq_zero_of_scalarStripModeSlice_eq_zero hp (Lp.memLp η) hmode).trans
    (Lp.coeFn_zero ℂ pDual μStrip).symm

/-- **Constant angled annihilators vanish.** Inside the modal gap the constant angled operator
`∂ₛ + J∂ₜ` (lower line real, upper line `span{e^{-iθ}}`) is invertible, so an `L^{4/3}` field
annihilating its range is zero. -/
theorem eq_zero_of_annihilates_scalarStripAngled_const (θ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hGap : ∀ k : ℤ, δ < |scalarStripModeRate k + θ|) (η : Lp ℂ pDual μStrip)
    (hAnn : ∀ x : StripW1p δ (scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ θ)) 4,
      (∫ z, ⟪η z, stripConstantPrincipal J δ
        (scalarStripAngledPlanes (BoundedContinuousFunction.const ℝ θ)) 4 x z⟫ ∂μStrip) = 0) :
    η = 0 := by
  apply scalarStripDualPair_injective
  ext g
  obtain ⟨x, rfl⟩ := (isInvertible_scalarStripAngled_const_of_weight_gap θ hδ hGap).bijective.2 g
  rw [scalarStripDualPair_apply, hAnn x, map_zero, zero_apply]

end JainFirst.Unconditional.Polygon.Torus
