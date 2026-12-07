module

public import JainFirst.Pairwise.NativeContinuationEndpointSewnCaps
public import JainFirst.Pairwise.NativeContinuationEndpointAreaApplication
public import JainFirst.StripEnergyClassFinalArea
import all JainFirst.StripRelativeClassSmooth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Area of the literal sewn endpoint caps

The lower half is the constant-clock collar of the raw cap's lower edge;
the upper half is the unchanged raw cap. Native change of variables therefore
reduces its area to the already proved full-product shear identity, without
identifying the sewn strip with the pointwise gauge pullback.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeCylindricalEdgeFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "P" => 𝓘(ℝ, Point)
local notation "T" => Icc (0 : ℝ) 1

private theorem integral_cap_square_radial_outer {g : Point → ℝ} (hg : Continuous g) :
    (∫ z in T ×ˢ T, g z) = ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, g (r, t) := by
  have hi : IntegrableOn g (T ×ˢ T) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hip : Integrable g ((volume.restrict T).prod (volume.restrict T)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    using integral_prod g hip

section NativeSewing

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (form : SmoothTwoForm I M)

private theorem continuous_native_cap_density {C : Point → M}
    (hC : ContMDiff P I ∞ C) : Continuous (planeAreaDensity form.val C) :=
  (form.isSmoothForm.of_le (by simp)).continuous_apply_mfderiv
    (hC.of_le (by simp)) (1, 0) (0, 1)

/-- Exact area of a smooth map whose two open halves are the indicated
affine reparametrizations. The seam contributes no integral. -/
theorem integral_planeAreaDensity_half_sewing {S L C : Point → M}
    (hS : ContMDiff P I ∞ S) (hL : ContMDiff P I ∞ L) (hC : ContMDiff P I ∞ C)
    (hleft : ∀ z, z.2 < (1 / 2 : ℝ) → S z = L (z.1, 2 * z.2))
    (hright : ∀ z, (1 / 2 : ℝ) < z.2 → S z = C (z.1, 2 * z.2 - 1)) :
    (∫ z in unitSquare, planeAreaDensity form.val S z) =
      (∫ z in unitSquare, planeAreaDensity form.val L z) +
      (∫ z in unitSquare, planeAreaDensity form.val C z) := by
  have hs := continuous_native_cap_density form hS
  have hl := continuous_native_cap_density form hL
  have hc := continuous_native_cap_density form hC
  have hdl (z : Point) (hz : z.2 < (1 / 2 : ℝ)) :
      planeAreaDensity form.val S z = 2 * planeAreaDensity form.val L (z.1, 2 * z.2) := by
    have heq : S =ᶠ[𝓝 z] fun w ↦ L (w.1, 2 * w.2) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hz] with w hw
      exact hleft w hw
    have h := planeAreaDensity_eq_of_eventuallyEq_prod (φ := form.val) (Ω := univ)
      heq ((hL.mdifferentiable (by simp) _).mdifferentiableWithinAt)
      (fun _ ↦ mem_univ _) (hasDerivAt_id z.1) ((hasDerivAt_id z.2).const_mul 2)
    simpa only [planeAreaDensity, mfderivWithin_univ, id, mul_one, one_mul] using h
  have hdr (z : Point) (hz : (1 / 2 : ℝ) < z.2) :
      planeAreaDensity form.val S z =
        2 * planeAreaDensity form.val C (z.1, 2 * z.2 - 1) := by
    have heq : S =ᶠ[𝓝 z] fun w ↦ C (w.1, 2 * w.2 - 1) := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hz] with w hw
      exact hright w hw
    have h := planeAreaDensity_eq_of_eventuallyEq_prod (φ := form.val) (Ω := univ)
      heq ((hC.mdifferentiable (by simp) _).mdifferentiableWithinAt)
      (fun _ ↦ mem_univ _) (hasDerivAt_id z.1)
      (((hasDerivAt_id z.2).const_mul 2).sub_const 1)
    simpa only [planeAreaDensity, mfderivWithin_univ, id, mul_one, one_mul] using h
  have hli : IntegrableOn (planeAreaDensity form.val L) (T ×ˢ T) :=
    hl.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hci : IntegrableOn (planeAreaDensity form.val C) (T ×ˢ T) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ z in T ×ˢ T, planeAreaDensity form.val S z) =
    (∫ z in T ×ˢ T, planeAreaDensity form.val L z) +
      (∫ z in T ×ˢ T, planeAreaDensity form.val C z)
  have hsum := integral_cap_square_radial_outer (hl.add hc)
  simp only [Pi.add_apply] at hsum
  rw [← integral_add hli hci, integral_cap_square_radial_outer hs, hsum]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  have hsr : Continuous (fun t : ℝ ↦ planeAreaDensity form.val S (r, t)) :=
    hs.comp (continuous_const.prodMk continuous_id)
  have hlr : Continuous (fun t : ℝ ↦ planeAreaDensity form.val L (r, t)) :=
    hl.comp (continuous_const.prodMk continuous_id)
  have hcr : Continuous (fun t : ℝ ↦ planeAreaDensity form.val C (r, t)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral.integral_add (hlr.intervalIntegrable 0 1) (hcr.intervalIntegrable 0 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hsr.intervalIntegrable 0 (1 / 2)) (hsr.intervalIntegrable (1 / 2) 1)]
  apply congrArg₂ (· + ·)
  · calc
      (∫ t in (0 : ℝ)..(1 / 2), planeAreaDensity form.val S (r, t)) =
          ∫ t in (0 : ℝ)..(1 / 2), 2 * planeAreaDensity form.val L (r, 2 * t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        exact hdl (r, t) ht.2
      _ = ∫ t in (0 : ℝ)..1, planeAreaDensity form.val L (r, t) := by
        rw [intervalIntegral.integral_const_mul]
        simpa [smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_left
          (f := fun t ↦ planeAreaDensity form.val L (r, t))
          (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) 2
  · calc
      (∫ t in (1 / 2 : ℝ)..1, planeAreaDensity form.val S (r, t)) =
          ∫ t in (1 / 2 : ℝ)..1, 2 * planeAreaDensity form.val C (r, 2 * t - 1) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro t ht
        exact hdr (r, t) ht.1
      _ = ∫ t in (0 : ℝ)..1, planeAreaDensity form.val C (r, t) := by
        rw [intervalIntegral.integral_const_mul]
        simpa [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.smul_integral_comp_mul_sub
          (f := fun t ↦ planeAreaDensity form.val C (r, t))
          (a := (1 / 2 : ℝ)) (b := (1 : ℝ)) 2 1

/-- A transverse-constant full-product map has zero area density. -/
theorem planeAreaDensity_lower_edge_zero {C : Point → M}
    (hC : ContMDiff P I ∞ C) (z : Point) :
    planeAreaDensity form.val (fun q ↦ C (q.1, 0)) z = 0 := by
  have h := planeAreaDensity_eq_of_eventuallyEq_prod (φ := form.val) (Ω := univ)
    (W := fun q ↦ C (q.1, 0)) (k := C) (f := id) (h := fun _ ↦ 0)
    (Eventually.of_forall fun _ ↦ rfl)
    ((hC.mdifferentiable (by simp) _).mdifferentiableWithinAt)
    (fun _ ↦ mem_univ _) (hasDerivAt_id z.1) (hasDerivAt_const z.2 (0 : ℝ))
  simpa only [mul_zero, zero_mul] using h

end NativeSewing

section FullProduct

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "F" => PlanarGraphContinuation.primitive W.outgoingProfile W.incomingProfile

/-- Exact area of the full sewn cap, with its added band and unchanged
original upper half. Only the two endpoints of the original lower edge occur
in the correction. -/
theorem integral_planeAreaDensity_endpointSewnCap (e : ℝ) {C : Point → M}
    (hC : ContMDiff P I ∞ C)
    (hflat : ∀ r t, t ≤ 0 → C (r, t) = C (r, 0)) :
    (∫ z in unitSquare, planeAreaDensity (edgeForm D).val (endpointSewnCap W e C) z) =
      (∫ z in unitSquare, planeAreaDensity (edgeForm D).val C z) +
        e * (F (C (1, 0)).1.1.re - F (C (0, 0)).1.1.re) := by
  let C₀ : Point → M := fun z ↦ C (z.1, 0)
  let L : Point → M := endpointShearedCap W e C₀
  have hC₀ : ContMDiff P I ∞ C₀ :=
    hC.comp (contDiff_fst.prodMk contDiff_const).contMDiff
  have hL : ContMDiff P I ∞ L := contMDiff_endpointShearedCap W e hC₀
  have hleft (z : Point) (hz : z.2 < (1 / 2 : ℝ)) :
      endpointSewnCap W e C z = L (z.1, 2 * z.2) := by
    dsimp only [endpointSewnCap, L, endpointShearedCap, C₀]
    rw [hflat z.1 (2 * z.2 - 1) (by linarith)]
  have hright (z : Point) (hz : (1 / 2 : ℝ) < z.2) :
      endpointSewnCap W e C z = C (z.1, 2 * z.2 - 1) := by
    simp only [endpointSewnCap, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * z.2),
      endpointShearedPath, sub_self, zero_mul, neg_zero, planarGaugeMotion_zero]
  have hzero : (∫ z in unitSquare, planeAreaDensity (edgeForm D).val C₀ z) = 0 := by
    simp only [C₀, planeAreaDensity_lower_edge_zero (edgeForm D) hC, integral_zero]
  have hθ : (∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t) = 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero t).hasDerivAt)
      ((Real.smoothTransition.contDiff.continuous_deriv (n := 1) le_rfl).intervalIntegrable 0 1)
    simpa only [Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero] using h
  have hband := integral_planeAreaDensity_endpointShearedCap W e hC₀
  change (∫ z in unitSquare, planeAreaDensity (edgeForm D).val L z) =
    (∫ z in unitSquare, planeAreaDensity (edgeForm D).val C₀ z) +
      PlanarGraphContinuation.endpointCapAreaCorrection W.outgoingProfile W.incomingProfile
        e (endpointCapPlane C₀) at hband
  rw [hzero, zero_add] at hband
  dsimp only [PlanarGraphContinuation.endpointCapAreaCorrection, endpointCapPlane, C₀] at hband
  rw [intervalIntegral.integral_mul_const, hθ, one_mul] at hband
  rw [integral_planeAreaDensity_half_sewing (edgeForm D)
    (contMDiff_endpointSewnCap W e hC) hL hC hleft hright, hband]
  exact add_comm _ _

/-- Vanishing area for the literal sewn caps at the original positive end.
The transverse plateau is a property of the retained raw chart caps. -/
theorem tendsto_area_endpointSewnCap_atInput
    (u : C(ChordInterval × ChordInterval, M)) {x : M}
    (hend : ∀ t, u (chordFinish, t) = x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    {caps : ℕ → Point → M} {L₀ L₁ : Set M}
    (hcaps : ∀ k, RadialEndpointCapAt («I» := I) (caps k) x
      (fun t ↦ stripMap u (a k, t)) L₀ L₁)
    (hflat : ∀ k r t, t ≤ 0 → caps k (r, t) = caps k (r, 0))
    (harea : Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (caps k) z) atTop (𝓝 0)) (e : ℝ) :
    Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (endpointSewnCap W e (caps k)) z)
      atTop (𝓝 0) := by
  let f : M → ℝ := fun q ↦ F q.1.1.re
  have hf : Continuous f :=
    (PlanarGraphContinuation.continuous_primitive
      (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous).comp
        (Complex.continuous_re.comp (continuous_fst.comp continuous_fst))
  have hdiff : Tendsto (fun k ↦ f (caps k (1, 0)) - f (caps k (0, 0))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [ha.eventually
      (eventually_scalar_readback_atInput u hend hf.continuousAt hε)] with k hk
    rw [dist_zero_right, Real.norm_eq_abs, (hcaps k).attaching, (hcaps k).centre]
    simpa only [Real.smoothTransition.zero] using hk 0
  have hadd := harea.add (hdiff.const_mul e)
  simp only [mul_zero, zero_add] at hadd
  apply hadd.congr'
  exact Eventually.of_forall fun k ↦
    (integral_planeAreaDensity_endpointSewnCap W e (hcaps k).smooth (hflat k)).symm

/-- The negative-end sewn cap has the same vanishing-area conclusion,
with the same original full compactification and endpoint. -/
theorem tendsto_area_endpointSewnCap_atOutput
    (u : C(ChordInterval × ChordInterval, M)) {x : M}
    (hend : ∀ t, u (chordStart, t) = x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atBot)
    {caps : ℕ → Point → M} {L₀ L₁ : Set M}
    (hcaps : ∀ k, RadialEndpointCapAt («I» := I) (caps k) x
      (fun t ↦ stripMap u (a k, t)) L₀ L₁)
    (hflat : ∀ k r t, t ≤ 0 → caps k (r, t) = caps k (r, 0))
    (harea : Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (caps k) z) atTop (𝓝 0)) (e : ℝ) :
    Tendsto (fun k ↦ ∫ z in unitSquare,
      planeAreaDensity (edgeForm D).val (endpointSewnCap W e (caps k)) z)
      atTop (𝓝 0) := by
  let f : M → ℝ := fun q ↦ F q.1.1.re
  have hf : Continuous f :=
    (PlanarGraphContinuation.continuous_primitive
      (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous).comp
        (Complex.continuous_re.comp (continuous_fst.comp continuous_fst))
  have hdiff : Tendsto (fun k ↦ f (caps k (1, 0)) - f (caps k (0, 0))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [ha.eventually
      (eventually_scalar_readback_atOutput u hend hf.continuousAt hε)] with k hk
    rw [dist_zero_right, Real.norm_eq_abs, (hcaps k).attaching, (hcaps k).centre]
    simpa only [Real.smoothTransition.zero] using hk 0
  have hadd := harea.add (hdiff.const_mul e)
  simp only [mul_zero, zero_add] at hadd
  apply hadd.congr'
  exact Eventually.of_forall fun k ↦
    (integral_planeAreaDensity_endpointSewnCap W e (hcaps k).smooth (hflat k)).symm

end FullProduct

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
