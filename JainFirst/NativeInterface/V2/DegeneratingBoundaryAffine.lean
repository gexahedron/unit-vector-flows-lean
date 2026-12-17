module

public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.Disc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Degeneration of positive affine disc rescalings

As the dilation tends to zero, the image of the source converges to the
finite target centre. The inverse converges to the output. The centres
may vary, and the convergence is uniform on compact sets avoiding the
appropriate boundary points.
-/

open Complex Filter Function Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.BoundaryAffine

open Floer

set_option backward.isDefEq.respectTransparency false

/-- Positive affine map of scale `s` sending `a` to `b`. -/
@[expose] def between (s a b : ℝ) (hs : 0 < s) : BoundaryAffine := ⟨s, hs, b - s*a⟩

theorem between_apply (s a b x : ℝ) (hs : 0 < s) :
    (between s a b hs).apply x = b + s*(x-a) := by
  unfold between apply
  ring

private theorem affine_im (a b s : ℝ) (hs : 0 ≤ s) {w : ℂ} (hw : 0 ≤ w.im) :
    0 ≤ ((b : ℂ) + (s : ℂ) * (w - (a : ℂ))).im := by
  simpa only [add_im, ofReal_im, mul_im, sub_im, ofReal_re, sub_zero, zero_mul, add_zero,
    zero_add] using mul_nonneg hs hw

private theorem between_gauge_cayley (s a b : ℝ) (hs : 0 < s) {w : ℂ} (hw : 0 ≤ w.im) :
    (between s a b hs).gauge.toFun (cayley w) =
      cayley ((b : ℂ) + (s : ℂ) * (w - (a : ℂ))) := by
  rw [(between s a b hs).gauge_cayley hw]
  unfold between
  push_cast
  congr 1
  ring

private theorem between_gauge_inverse_cayley (s a b : ℝ) (hs : 0 < s) {w : ℂ} (hw : 0 ≤ w.im) :
    (between s a b hs).gauge.invFun (cayley w) =
      ((w - (b : ℂ)) + (s : ℂ) * ((a : ℂ) - I)) /
        ((w - (b : ℂ)) + (s : ℂ) * ((a : ℂ) + I)) := by
  let q : ℂ := (a : ℂ) + (w - (b : ℂ)) / (s : ℂ)
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hq : 0 ≤ q.im := by
    have hEq : q = (a : ℂ) + ((s⁻¹ : ℝ) : ℂ) * (w - (b : ℂ)) := by
      unfold q
      rw [ofReal_inv, div_eq_mul_inv, mul_comm ((s : ℂ)⁻¹)]
    rw [hEq]
    exact affine_im b a s⁻¹ (inv_nonneg.mpr hs.le) hw
  have h := between_gauge_cayley s a b hs hq
  have hCancel : (b : ℂ) + (s : ℂ) * (q - (a : ℂ)) = w := by
    unfold q
    field_simp [hsC]
    ring
  rw [hCancel] at h
  have hv := (between s a b hs).gauge.inverse.1 (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hq).1
  change (between s a b hs).gauge.invFun ((between s a b hs).gauge.toFun (cayley q)) = cayley q at hv
  rw [h] at hv
  rw [hv, cayley]
  have hn : (q - I) * (s : ℂ) = (w - (b : ℂ)) + (s : ℂ) * ((a : ℂ) - I) := by
    unfold q
    field_simp [hsC]
    ring
  have hd : (q + I) * (s : ℂ) = (w - (b : ℂ)) + (s : ℂ) * ((a : ℂ) + I) := by
    unfold q
    field_simp [hsC]
    ring
  rw [← hn, ← hd, mul_div_mul_right _ _ hsC]

private def forwardFormula (w : (ℝ × ℝ × ℝ) × ℂ) : ℂ :=
  cayley ((w.1.2.2 : ℂ) + (w.1.1 : ℂ) * (inverseCayley w.2 - (w.1.2.1 : ℂ)))

private def inverseFormula (w : (ℝ × ℝ × ℝ) × ℂ) : ℂ :=
  ((inverseCayley w.2 - (w.1.2.2 : ℂ)) + (w.1.1 : ℂ) * ((w.1.2.1 : ℂ) - I)) /
    ((inverseCayley w.2 - (w.1.2.2 : ℂ)) + (w.1.1 : ℂ) * ((w.1.2.1 : ℂ) + I))

private theorem forward_zero (a b : ℝ) (z : ℂ) : forwardFormula ((0,a,b),z) = realBoundaryPoint b := by
  simp [forwardFormula, realBoundaryPoint, cayley]

private theorem inverse_ne_center {z : ℂ} (h1 : z ≠ 1) {b : ℝ} (hb : z ≠ realBoundaryPoint b) :
    inverseCayley z - (b : ℂ) ≠ 0 := by
  intro h
  have hEq := sub_eq_zero.mp h
  have hZ := cayley_inverseCayley h1
  rw [hEq] at hZ
  exact hb hZ.symm

private theorem inverse_zero (a b : ℝ) {z : ℂ} (h1 : z ≠ 1) (hb : z ≠ realBoundaryPoint b) :
    inverseFormula ((0,a,b),z) = 1 := by
  simpa only [inverseFormula, ofReal_zero, zero_mul, add_zero] using div_self (inverse_ne_center h1 hb)

private theorem inverseCoord_continuousAt (a b : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt (fun w : (ℝ × ℝ × ℝ) × ℂ ↦ inverseCayley w.2) ((0,a,b),z) := by
  have hP : ContinuousAt (Prod.snd : (ℝ × ℝ × ℝ) × ℂ → ℂ) ((0,a,b),z) := continuousAt_snd
  simpa only [Function.comp_def] using (inverseCayley_continuousAt hz).comp hP

private theorem forward_continuousAt_zero (a b : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ContinuousAt forwardFormula ((0,a,b),z) := by
  have hw := inverseCoord_continuousAt a b hz
  have hden : (b : ℂ) + ((0 : ℝ) : ℂ) * (inverseCayley z - (a : ℂ)) + I ≠ 0 := by
    simpa only [ofReal_zero, zero_mul, add_zero] using
      add_I_ne_zero_of_im_nonneg (z := (b : ℂ)) (by simp)
  unfold forwardFormula cayley
  fun_prop

private theorem inverse_continuousAt_zero (a b : ℝ) {z : ℂ} (h1 : z ≠ 1) (hb : z ≠ realBoundaryPoint b) :
    ContinuousAt inverseFormula ((0,a,b),z) := by
  have hw := inverseCoord_continuousAt a b h1
  have hden : (inverseCayley z - (b : ℂ)) + ((0 : ℝ) : ℂ) * ((a : ℂ) + I) ≠ 0 := by
    simpa only [ofReal_zero, zero_mul, add_zero] using inverse_ne_center h1 hb
  unfold inverseFormula
  fun_prop

private theorem tendstoUniformlyOn_of_joint {E : Type} [TopologicalSpace E] {s : ℕ → E} {s₀ : E}
    (hs : Tendsto s atTop (𝓝 s₀)) {K : Set ℂ} (hK : IsCompact K)
    {F : E × ℂ → ℂ} {v : ℂ} (hcont : ∀ z ∈ K, ContinuousAt F (s₀,z)) (hconst : ∀ z ∈ K, F (s₀,z) = v) :
    TendstoUniformlyOn (fun k z ↦ F (s k,z)) (fun _ ↦ v) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hp : Tendsto (fun q : ℕ × ℂ ↦ (s q.1,q.2)) (atTop ×ˢ 𝓝[K] z) (𝓝 (s₀,z)) :=
    (hs.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have hF := (hcont z hz).tendsto.comp hp
  rw [hconst z hz] at hF
  exact (tendsto_const_nhds.prodMk_nhds hF).mono_right (nhds_le_uniformity v)

theorem between_forward_tendstoUniformlyOn (s a b : ℕ → ℝ) (hp : ∀ k, 0 < s k)
    {a₀ b₀ : ℝ} (hs : Tendsto s atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (K : Set ℂ) (hK : IsCompact K) (hKS : ∀ z ∈ K, z ∈ closedDisc ∧ z ≠ 1) :
    TendstoUniformlyOn (fun k ↦ (between (s k) (a k) (b k) (hp k)).gauge.toFun)
      (fun _ ↦ realBoundaryPoint b₀) atTop K := by
  have h := tendstoUniformlyOn_of_joint (hs.prodMk_nhds (ha.prodMk_nhds hb)) hK
    (F := forwardFormula) (fun z hz ↦ forward_continuousAt_zero a₀ b₀ (hKS z hz).2)
    (fun z _ ↦ forward_zero a₀ b₀ z)
  refine h.congr (Eventually.of_forall fun k z hz ↦ ?_)
  have hZ := hKS z hz
  have hF := between_gauge_cayley (s k) (a k) (b k) (hp k) (inverseCayley_im_nonneg hZ.1 hZ.2)
  rw [cayley_inverseCayley hZ.2] at hF
  exact hF.symm

theorem between_inverse_tendstoUniformlyOn (s a b : ℕ → ℝ) (hp : ∀ k, 0 < s k)
    {a₀ b₀ : ℝ} (hs : Tendsto s atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (K : Set ℂ) (hK : IsCompact K) (hKS : ∀ z ∈ K, z ∈ closedDisc ∧ z ≠ 1 ∧ z ≠ realBoundaryPoint b₀) :
    TendstoUniformlyOn (fun k ↦ (between (s k) (a k) (b k) (hp k)).gauge.invFun)
      (fun _ ↦ 1) atTop K := by
  have h := tendstoUniformlyOn_of_joint (hs.prodMk_nhds (ha.prodMk_nhds hb)) hK
    (F := inverseFormula) (fun z hz ↦ inverse_continuousAt_zero a₀ b₀ (hKS z hz).2.1 (hKS z hz).2.2)
    (fun z hz ↦ inverse_zero a₀ b₀ (hKS z hz).2.1 (hKS z hz).2.2)
  refine h.congr (Eventually.of_forall fun k z hz ↦ ?_)
  have hZ := hKS z hz
  have hF := between_gauge_inverse_cayley (s k) (a k) (b k) (hp k) (inverseCayley_im_nonneg hZ.1 hZ.2.1)
  rw [cayley_inverseCayley hZ.2.1] at hF
  exact hF.symm

end JainFirst.NativeInterface.V2.BoundaryAffine

