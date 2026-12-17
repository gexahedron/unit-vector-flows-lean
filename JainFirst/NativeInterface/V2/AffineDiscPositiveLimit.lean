module

public import JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.Disc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Uniform limits of nondegenerate affine gauges

The polynomial fractional-linear formula includes the common output
at infinity. Uniform convergence and its inverse are both on the
entire closed disc.
-/

open Complex Filter Function Metric Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.BoundaryAffine

open Floer

set_option backward.isDefEq.respectTransparency false

private def linearPart (a : ℝ) (z : ℂ) : ℂ := I * (1 + z) - (a : ℂ) * (1 - z)

private def forwardDen (s a b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ) + I) * (1 - z) + (s : ℂ) * linearPart a z

private def forwardDiscFormula (q : (ℝ × ℝ × ℝ) × ℂ) : ℂ :=
  (((q.1.2.2 : ℂ) - I) * (1 - q.2) + (q.1.1 : ℂ) * linearPart q.1.2.1 q.2) /
    forwardDen q.1.1 q.1.2.1 q.1.2.2 q.2

private theorem forwardDen_mul (s a b : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ((b : ℂ) + (s : ℂ) * (inverseCayley z - (a : ℂ)) + I) * (1 - z) =
      forwardDen s a b z := by
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h := div_mul_cancel₀ (I * (1 + z)) hd
  change inverseCayley z * (1 - z) = I * (1 + z) at h
  unfold forwardDen linearPart
  linear_combination (s : ℂ) * h

private theorem forwardNum_mul (s a b : ℝ) {z : ℂ} (hz : z ≠ 1) :
    ((b : ℂ) + (s : ℂ) * (inverseCayley z - (a : ℂ)) - I) * (1 - z) =
      ((b : ℂ) - I) * (1 - z) + (s : ℂ) * linearPart a z := by
  have hd : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h := div_mul_cancel₀ (I * (1 + z)) hd
  change inverseCayley z * (1 - z) = I * (1 + z) at h
  unfold linearPart
  linear_combination (s : ℂ) * h

private theorem forwardDen_ne_zero (s a b : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc) :
    forwardDen s a b z ≠ 0 := by
  by_cases h1 : z = 1
  · subst z
    simp [forwardDen, linearPart, ofReal_ne_zero.mpr hs.ne', I_ne_zero]
  · have hIm := affine_im a b s hs.le (inverseCayley_im_nonneg hz h1)
    rw [← forwardDen_mul s a b h1]
    exact mul_ne_zero (add_I_ne_zero_of_im_nonneg hIm) (sub_ne_zero.mpr fun h ↦ h1 h.symm)

private theorem between_forwardDiscFormula (s a b : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc) :
    (between s a b hs).gauge.toFun z = forwardDiscFormula ((s,a,b),z) := by
  by_cases h1 : z = 1
  · subst z
    rw [gauge_one]
    have h : ((b : ℂ) - I) * (1 - (1 : ℂ)) + (s : ℂ) * linearPart a 1 = forwardDen s a b 1 := by
      simp [forwardDen]
    change (1 : ℂ) = (((b : ℂ) - I) * (1 - (1 : ℂ)) + (s : ℂ) * linearPart a 1) / forwardDen s a b 1
    rw [h, div_self (forwardDen_ne_zero s a b hs hz)]
  · have h := between_gauge_cayley s a b hs (inverseCayley_im_nonneg hz h1)
    rw [cayley_inverseCayley h1] at h
    rw [h]
    unfold forwardDiscFormula cayley
    change _ = (((b : ℂ) - I) * (1 - z) + (s : ℂ) * linearPart a z) / forwardDen s a b z
    rw [← forwardNum_mul s a b h1, ← forwardDen_mul s a b h1,
      mul_div_mul_right _ _ (sub_ne_zero.mpr fun h ↦ h1 h.symm)]

private theorem forwardDiscFormula_continuousAt (s a b : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc) :
    ContinuousAt forwardDiscFormula ((s,a,b),z) := by
  have hd : forwardDen s a b z ≠ 0 := forwardDen_ne_zero s a b hs hz
  unfold forwardDen linearPart at hd
  unfold forwardDiscFormula forwardDen linearPart
  fun_prop

private theorem uniform_of_joint {E : Type} [TopologicalSpace E] {cs : ℕ → E} {c : E}
    (hc : Tendsto cs atTop (𝓝 c)) {K : Set ℂ} (hK : IsCompact K)
    {F : E × ℂ → ℂ} (hF : ∀ z ∈ K, ContinuousAt F (c,z)) :
    TendstoUniformlyOn (fun k z ↦ F (cs k,z)) (fun z ↦ F (c,z)) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hId : Tendsto (fun q : ℕ × ℂ ↦ q.2) (atTop ×ˢ 𝓝[K] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hs : Tendsto (fun q : ℕ × ℂ ↦ (cs q.1,q.2)) (atTop ×ˢ 𝓝[K] z) (𝓝 (c,z)) :=
    (hc.comp tendsto_fst).prodMk_nhds hId
  have h0 : Tendsto (fun q : ℕ × ℂ ↦ (c,q.2)) (atTop ×ˢ 𝓝[K] z) (𝓝 (c,z)) :=
    tendsto_const_nhds.prodMk_nhds hId
  exact (((hF z hz).tendsto.comp h0).prodMk_nhds ((hF z hz).tendsto.comp hs)).mono_right
    (nhds_le_uniformity (F (c,z)))

theorem between_forward_positive_uniform (s a b : ℕ → ℝ) (hp : ∀ k, 0 < s k)
    {s₀ a₀ b₀ : ℝ} (h₀ : 0 < s₀)
    (hs : Tendsto s atTop (𝓝 s₀)) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    TendstoUniformlyOn (fun k ↦ (between (s k) (a k) (b k) (hp k)).gauge.toFun)
      (between s₀ a₀ b₀ h₀).gauge.toFun atTop closedDisc := by
  have h := uniform_of_joint (hs.prodMk_nhds (ha.prodMk_nhds hb)) (isCompact_closedBall 0 1)
    (F := forwardDiscFormula) (fun _ hz ↦ forwardDiscFormula_continuousAt s₀ a₀ b₀ h₀ hz)
  have H := h.congr
    (Eventually.of_forall fun k _ hz ↦ (between_forwardDiscFormula (s k) (a k) (b k) (hp k) hz).symm)
  exact H.congr_right (fun _ hz ↦ (between_forwardDiscFormula s₀ a₀ b₀ h₀ hz).symm)

end JainFirst.NativeInterface.V2.BoundaryAffine

namespace JainFirst.Floer.DiscAutomorphism

theorem invFun_uniform_of_toFun_uniform (gs : ℕ → DiscAutomorphism) (g : DiscAutomorphism)
    (hg : TendstoUniformlyOn (fun k ↦ (gs k).toFun) g.toFun atTop closedDisc) :
    TendstoUniformlyOn (fun k ↦ (gs k).invFun) g.invFun atTop closedDisc := by
  have hC : IsCompact closedDisc := isCompact_closedBall 0 1
  have hU := Metric.uniformContinuousOn_iff.1 (hC.uniformContinuousOn_of_continuous g.continuous_inv)
  rw [Metric.tendstoUniformlyOn_iff] at ⊢ hg
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hU ε hε
  filter_upwards [hg δ hδ] with k hk
  intro z hz
  let w := (gs k).invFun z
  have hw : w ∈ closedDisc := (gs k).mapsTo_closed_inv hz
  have hDist : dist z (g.toFun w) < δ := by
    rw [← (gs k).inverse.2 hz, dist_comm ((gs k).toFun w)]
    exact hk w hw
  have hOut := h z hz (g.toFun w) (g.mapsTo_closed hw) hDist
  rw [g.inverse.1 hw] at hOut
  exact hOut

theorem trans_toFun_uniform {fs gs : ℕ → DiscAutomorphism} {f g : DiscAutomorphism}
    (hf : TendstoUniformlyOn (fun k ↦ (fs k).toFun) f.toFun atTop closedDisc)
    (hg : TendstoUniformlyOn (fun k ↦ (gs k).toFun) g.toFun atTop closedDisc) :
    TendstoUniformlyOn (fun k ↦ ((fs k).trans (gs k)).toFun) (f.trans g).toFun atTop closedDisc := by
  have hC : IsCompact closedDisc := isCompact_closedBall 0 1
  have hU := Metric.uniformContinuousOn_iff.1 (hC.uniformContinuousOn_of_continuous g.continuous)
  rw [Metric.tendstoUniformlyOn_iff] at ⊢ hf hg
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hU (ε / 2) (half_pos hε)
  filter_upwards [hf δ hδ, hg (ε / 2) (half_pos hε)] with k hfk hgk
  intro z hz
  let y := f.toFun z
  let w := (fs k).toFun z
  have hy := f.mapsTo_closed hz
  have hw := (fs k).mapsTo_closed hz
  have H := h y hy w hw (hfk z hz)
  change dist (g.toFun y) ((gs k).toFun w) < ε
  exact (dist_triangle (g.toFun y) (g.toFun w) ((gs k).toFun w)).trans_lt (by
    have h1 := hgk w hw
    linarith)

end JainFirst.Floer.DiscAutomorphism

