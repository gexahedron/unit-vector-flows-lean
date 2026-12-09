module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.IdTargets

/-!
# The crossed identities and `one₃` of GZ on targets (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9), targets:
`cross₁`, `cross₂`, `one₃`, `cross₃`, `cross₄` for the target maps (multiplications). The output cap
transport is `−(S_in.weight / S_out.weight)` times the input one where the frames are opposite
(`capTargetOf_cross`), matching the sign `−1` of `outputCapReadY` / `outputCapWriteY`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

section Targets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ

/-- `χ` vanishes at points of output depth `≥ 4`. -/
theorem gzChi_eq_zero {z : ℂ} (hz : z ∈ Floer.openDisc) (hd : 4 ≤ R.endDepth 0 z) : gzChi R z = 0 := by
  rw [gzChi_of_mem R (DiscBoundaryExpansion.openDisc_subset_surface _ hz),
    capCutoffOf_eq_one (openDisc_subset_surface' hz) (show (3 : ℝ) + 1 ≤ R.endDepth 0 z by
      change (4 : ℝ) ≤ R.endDepth 0 z at hd; linarith)]
  ring

theorem gz_ecos_out (q : Point) : excisionCos 1 (-(stripShift τ q).1) = gzCosOut τ q.1 := by
  rw [stripShift_apply, gzCosOut]
  ring_nf

/-! #### `cross₁` on targets -/

include h in
/-- **`cross₁`, targets**: `Q.b₃₁ ∘ Q.a₂₃ = Q.b₄₁ ∘ Q.a₂₄`. -/
theorem gzCross₁Y :
    (gzB₃₁Y R h K₀in).comp (gzA₂₃Y R h) = (gzB₄₁Y R h).comp (gzA₂₄Y R h K₀in K₀out) := by
  have hac : (Sin).measure ≪ discMeasure := polygonMeasure_absolutelyContinuous_disc _
  refine ContinuousLinearMap.ext fun y ↦ ?_
  apply Lp.ext
  change (bodyReadY (V := V) R h.hL h.hδ K₀in (gzBodyTgtInv R h (gzInTgt R h y.1 + gzOutTgt R h y.2)) :
      Point → V) =ᵐ[μ] (zInReadY (V := V) (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1) +
      zOutWriteY R h.hδ (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2) :
        StripLp (E := V) 4)
  have hT := ae_strip_of_ae_inputCap R i₁ (h.hρ R) zero_le_one K₀in
    (((gzBodyTgtInv_ae R h (gzInTgt R h y.1 + gzOutTgt R h y.2)).and
      (hac.ae_eq (Lp.coeFn_add (gzInTgt R h y.1) (gzOutTgt R h y.2)))).and
      (((hac.ae_eq (gzInTgt_ae R h y.1)).and (hac.ae_eq (gzOutTgt_ae R h y.2))).and
        (ae_mem_polygonOpenDisc (Sin))))
  filter_upwards [bodyReadY_ae R h.hL h.hδ K₀in (gzBodyTgtInv R h (gzInTgt R h y.1 + gzOutTgt R h y.2)),
    hT, Lp.coeFn_add (zInReadY (V := V) (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1))
      (zOutWriteY R h.hδ (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2)),
    zInReadY_ae (inputCapReadY (V := V) R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1),
    inputCapReadY_ae R i₁ (h.hρ R) zero_le_one h.hδ K₀in y.1,
    zOutWriteY_ae R h.hδ (outputCapReadY (V := V) R (h.hρ' R) zero_le_one h.hδ K₀out y.2),
    ae_stripShift τ (outputCapReadY_ae R (h.hρ' R) zero_le_one h.hδ K₀out y.2),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with q e1 e2 e3 e4 e5 e6 e7 hq
  rw [e1, e3, Pi.add_apply, e4, e5, e6, e7, strip_zero_shift, gz_ecos_out]
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  by_cases hlt : q.1 < L + 1
  · obtain ⟨⟨f1, f2⟩, ⟨f3, f4⟩, hz⟩ := e2 hlt
    have hΓ : Γ₁ (R.strip i₁ q) = q := gzCoord_strip R hqC
    have hzS := openDisc_subset_surface' (d := d) hz
    rw [f1, f2, Pi.add_apply, f3, f4, map_add, map_smul, map_smul, gz_capTarget_inv R h hz, gzChi_eq R hz,
      gzSigmaIn_eq R hzS, gzSigmaOut_eq R hzS, hΓ]
    by_cases hd : R.endDepth 0 (R.strip i₁ q) ≤ L' + 1
    · obtain ⟨g1, -⟩ := gzSout_eq_neg_Sin R (L := L) (δ := δ) hz (by rw [hΓ]; linarith) hd
      have hwI := (gzSin_weight_pos R (L := L) (δ := δ) hqC).ne'
      have hwO := (gzSout_weight_pos R (L' := L') (δ := δ) hqC).ne'
      rw [capTargetInvOf_cross A (S := Sout) (S' := Sin) (by rw [g1, neg_neg]) hwO,
        gz_capTargetOut_inv R h hz]
      have ein := gz_cross_in R q.1
      have eout := gz_cross_out R q.1
      have key := gz_cross_ratio_out R (L := L) (L' := L') (δ := δ) hqC
      simp only [gzCosIn] at ein
      linear_combination (norm := module)
        (capStripRatio R i₁ (L := L) (δ := δ) q * ein) • y.1 (R.strip i₁ q) +
        (-((Sin).weight (R.strip i₁ q) / (Sout).weight (R.strip i₁ q)) *
            capStripRatio R i₁ (L := L) (δ := δ) q * eout -
          gzSinOut τ q.1 * gzCosOut τ q.1 * key) • y.2 (R.strip i₁ q)
    · have hd4 : 4 ≤ R.endDepth 0 (R.strip i₁ q) := by linarith [h.hL', not_le.1 hd]
      have hχ := gzChi_eq_zero R hz hd4
      rw [gzChi_eq R hz, hΓ] at hχ
      have hs : q.1 ≤ -4 - τ := by
        have := endDepth_zero_eq R (openDisc_subset_pairSurface hz)
        rw [hΓ] at this
        linarith
      rw [hχ, gzSinIn_of_le (by linarith [(gzShift_pos R).le]),
        gzCosOut_of_le (by linarith)]
      simp
  · have hge : 2 ≤ q.1 := by linarith [h.hL]
    rw [gzBody_of_ge hge, excisionCos_of_ge (show (1 : ℝ) + 1 ≤ q.1 by linarith),
      gzSinOut_of_ge (show -1 - τ ≤ q.1 by linarith [(gzShift_pos R).le])]
    simp

end Targets

end JainFirst.Unconditional.Polygon.Caps.Degree
