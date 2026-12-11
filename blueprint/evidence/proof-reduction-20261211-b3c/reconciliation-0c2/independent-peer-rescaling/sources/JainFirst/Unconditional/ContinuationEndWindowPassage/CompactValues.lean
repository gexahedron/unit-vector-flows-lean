module

public import JainFirst.CompactnessG3dSubsequence

/-! Compactness on the complement of the supplied concentration set.
Local estimates may hold only eventually, since successive compact
windows enter the same autonomous end at different sequence indices. -/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped NNReal Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

set_option autoImplicit false

/-- An eventual local Lipschitz bound and individual continuity imply
equicontinuity: intersect the neighbourhoods for the finite early terms. -/
theorem equicontinuousOn_of_eventually_local_lipschitz {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {U : Set X} {f : ℕ → X → Y}
    (hf : ∀ n, ContinuousOn (f n) U)
    (h : ∀ x ∈ U, ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∀ᶠ n in atTop,
      LipschitzOnWith L (f n) (U ∩ ball x r)) : EquicontinuousOn f U := by
  intro x hx
  obtain ⟨r, hr, L, hLip⟩ := h x hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 hLip
  refine Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.2 fun ε hε ↦ ?_
  have hsmall : ∀ᶠ y in 𝓝[U] x, (L : ℝ) * dist x y < ε := by
    have hc : Continuous (fun y : X ↦ (L : ℝ) * dist x y) :=
      continuous_const.mul (continuous_const.dist continuous_id)
    have hlim : Tendsto (fun y : X ↦ (L : ℝ) * dist x y) (𝓝[U] x) (𝓝 0) := by
      simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
    exact hlim.eventually (gt_mem_nhds hε)
  have hearly : ∀ᶠ y in 𝓝[U] x, ∀ n : Fin N, dist (f n x) (f n y) < ε := by
    refine eventually_all.2 fun n ↦ ?_
    have hlim : Tendsto (fun y : X ↦ dist (f n x) (f n y)) (𝓝[U] x) (𝓝 0) := by
      have hc : Tendsto (fun _ : X ↦ f n x) (𝓝[U] x) (𝓝 (f n x)) := tendsto_const_nhds
      simpa using hc.dist (hf n x hx)
    exact hlim.eventually (gt_mem_nhds hε)
  have hnear : ∀ᶠ y in 𝓝[U] x, y ∈ U ∩ ball x r :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hr))
  filter_upwards [hnear,hsmall,hearly] with y hy hyε hyearly n
  by_cases hn : N ≤ n
  · exact ((hN n hn).dist_le_mul x ⟨hx,mem_ball_self hr⟩ y hy).trans_lt hyε
  · exact hyearly ⟨n,lt_of_not_ge hn⟩

/-- Extract one subsequence on the complement of the given finite set;
there is no re-extraction of the concentration set or the windows. -/
theorem exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz
    {X Y : Type*} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    [MetricSpace Y] {S : Set X} (hS : IsClosed S) (Z : Finset X)
    {K : Set Y} (hK : IsCompact K) {f : ℕ → X → Y}
    (hf : ∀ n, ContinuousOn (f n) S)
    (hfK : ∀ n, MapsTo (f n) S K)
    (h : ∀ x ∈ S \ (Z : Set X), ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∀ᶠ n in atTop,
      LipschitzOnWith L (f n) ((S \ (Z : Set X)) ∩ ball x r)) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ ContinuousOn g (S \ (Z : Set X)) ∧
      MapsTo g (S \ (Z : Set X)) K ∧ TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (S \ (Z : Set X)) := by
  classical
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  let U : Set S := Subtype.val ⁻¹' (↑Z : Set X)ᶜ
  have hU : IsOpen U := Z.finite_toSet.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hm : MapsTo (Subtype.val : S → X) U (S \ (Z : Set X)) := fun x hx ↦ ⟨x.2, hx⟩
  have hEqui := equicontinuousOn_of_eventually_local_lipschitz
    (fun n ↦ (hf n).mono sdiff_subset) h
  have hEqui' : EquicontinuousOn (fun n (x : S) ↦ f n x) U := by
    intro x hx
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro ε hε
    exact (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin hm).eventually
      (Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1 (hEqui x (hm hx)) ε hε)
  obtain ⟨φ,hφ,v,hv⟩ := hEqui'.exists_strictMono_tendstoLocallyUniformlyOn hU
    (fun x hx ↦ ⟨K,hK,fun n ↦ hfK n (hm hx).1⟩)
  let g : X → Y := fun x ↦ if hx : x ∈ S then v ⟨x,hx⟩ else f 0 x
  have hconv : TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (S \ (Z : Set X)) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    let a : ↥(S \ (Z : Set X)) → S := fun x ↦ ⟨x,x.2.1⟩
    have ha : Continuous a := continuous_subtype_val.subtype_mk _
    have hmaps : MapsTo a univ U := fun x _ ↦ x.2.2
    have hc := hv.comp a hmaps ha.continuousOn
    rw [tendstoLocallyUniformlyOn_univ] at hc
    have hg : (fun x : ↥(S \ (Z : Set X)) ↦ g x) = v ∘ a :=
      funext fun x ↦ dite_eq_left x.2.1
    change TendstoLocallyUniformly _ (fun x : ↥(S \ (Z : Set X)) ↦ g x) _
    rw [hg]
    exact hc
  refine ⟨φ,g,hφ,hconv.continuousOn (Eventually.of_forall fun n ↦ (hf (φ n)).mono sdiff_subset).frequently,
    ?_,hconv⟩
  exact fun x hx ↦ hK.isClosed.mem_of_tendsto (hconv.tendsto_at hx)
    (Eventually.of_forall fun n ↦ hfK (φ n) hx.1)

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz
