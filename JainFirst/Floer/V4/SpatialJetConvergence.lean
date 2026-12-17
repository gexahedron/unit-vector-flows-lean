module

public import JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.RelativeRescaling

/-! Joint smoothness gives compact-uniform convergence of the actual spatial jets. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

/-- A jointly smooth family on an open parameter set has convergent spatial
within-jets on every compact set of spatial points. -/
theorem spatialJets_tendstoUniformlyOn_of_joint
    {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ → A} {a : A} {U : Set A} {V K : Set E} {G : A × E → F}
    (hU : IsOpen U) (ha : a ∈ U) (hs : Tendsto s atTop (𝓝 a))
    (hV : UniqueDiffOn ℝ V) (hK : IsCompact K) (hKS : K ⊆ V)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ V)) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r (fun z ↦ G (s k, z)) V)
      (iteratedFDerivWithin ℝ r (fun z ↦ G (a, z)) V) atTop K := by
  let J (q : A × E) := iteratedFDerivWithin ℝ r (fun z ↦ G (q.1, z)) V q.2
  have hJ : ContinuousOn J (U ×ˢ V) :=
    hG.continuousOn_iteratedFDerivWithin_prod_right (hU.uniqueDiffOn.prod hV) r (by simp)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z hz
  have hk : Tendsto (fun q : ℕ × E ↦ (s q.1, q.2)) (atTop ×ˢ 𝓝[K] z) (𝓝[U ×ˢ V] (a,z)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hs.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds), ?_⟩
    filter_upwards [tendsto_fst.eventually (hs.eventually (hU.mem_nhds ha)),
      tendsto_snd.eventually self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq, hKS hq'⟩
  have h₀ : Tendsto (fun q : ℕ × E ↦ (a, q.2)) (atTop ×ˢ 𝓝[K] z) (𝓝[U ×ˢ V] (a,z)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds), ?_⟩
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with q hq
    exact ⟨ha, hKS hq⟩
  have hc := (hJ (a,z) ⟨ha, hKS hz⟩).tendsto
  exact ((hc.comp h₀).prodMk_nhds (hc.comp hk)).mono_right (nhds_le_uniformity (J (a,z)))

/-- A fixed disc automorphism has an ambient smooth formula in a neighborhood
of every point of the closed disc. -/
theorem DiscAutomorphism.exists_smooth_closedDisc_extension (f : DiscAutomorphism) :
    ∃ g : ℂ → ℂ, EqOn g f.toFun closedDisc ∧ ∀ z ∈ closedDisc, ContDiffAt ℝ ∞ g z := by
  obtain ⟨c, a, ha, hf⟩ := exists_fractionalLinear f
  refine ⟨fun z ↦ fractionalLinear ((c,a), z), hf.symm, ?_⟩
  intro z hz
  have hden : 1 - (starRingEnd ℂ) a * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.1 hz) ha
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ ↦ w - a) z := contDiffAt_id.sub contDiffAt_const
  have hd : ContDiffAt ℝ ∞ (fun w : ℂ ↦ 1 - (starRingEnd ℂ) a * w) z :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  simpa only [fractionalLinear, div_eq_mul_inv, Pi.inv_apply] using!
    (contDiffAt_const (c := c)).mul (hn.mul (hd.inv hden))

end JainFirst.Floer.V4
