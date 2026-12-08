module

public import TauCeti.Topology.ContinuousMap.Ascoli
public import Mathlib.Analysis.Complex.Basic

/-!
# Arzelà–Ascoli with finite prefixes varying over an exhaustion

On each compact window the maps need only satisfy equicontinuity and compactness
after a window-dependent index. Replacing that finite prefix before taking the
countable product of compact sets gives one subsequence on the entire source.
The limits on overlapping windows agree by uniqueness of pointwise limits.
-/

public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- One common Ascoli subsequence on a countable compact neighbourhood
exhaustion. The source may be punctured or any other non-closed set. -/
theorem exists_locallyUniformlyOn_subseq_of_compact_neck_exhaustion
    {Y : Type} [MetricSpace Y] {S : Set ℂ} {K : ℕ → Set ℂ}
    (hK : ∀ m, IsCompact (K m)) (hKS : ∀ m, K m ⊆ S)
    (hNhd : ∀ x ∈ S, ∃ m, x ∈ K m ∧ K m ∈ 𝓝[S] x)
    {f : ℕ → ℂ → Y}
    (hcompact : ∀ m : ℕ, ∃ N : ℕ,
      EquicontinuousOn (fun n ↦ f (n + N)) (K m) ∧
      ∀ x ∈ K m, ∃ Q, IsCompact Q ∧ ∀ n, f (n + N) x ∈ Q) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → Y), StrictMono σ ∧ ContinuousOn g S ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (σ n)) g atTop S := by
  classical
  let (m : ℕ) : CompactSpace (K m) := isCompact_iff_compactSpace.1 (hK m)
  choose N hN using hcompact
  let q (m n : ℕ) := max n (N m) - N m
  have hq (m n : ℕ) : q m n + N m = max n (N m) :=
    Nat.sub_add_cancel (le_max_right _ _)
  have he (m : ℕ) : EquicontinuousOn (fun n ↦ f (max n (N m))) (K m) := by
    simpa only [Function.comp_def, hq] using ((hN m).1.comp (q m))
  let u : (m : ℕ) → ℕ → C(K m, Y) := fun m n ↦
    ⟨fun x ↦ f (max n (N m)) x, ((he m).continuousOn n).domRestrict⟩
  have hc (m : ℕ) : IsCompact (closure (range (u m))) := by
    apply ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      ((equicontinuous_restrict_iff _).2 (he m))
    intro x
    obtain ⟨Q, hQ, hxQ⟩ := (hN m).2 x x.2
    refine ⟨Q, hQ, fun n ↦ ?_⟩
    change f (max n (N m)) x ∈ Q
    simpa only [hq] using hxQ (q m n)
  have (m : ℕ) : FirstCountableTopology C(K m, Y) := by
    have : Filter.IsCountablyGenerated (uniformity C(K m, Y)) := inferInstance
    exact UniformSpace.firstCountableTopology _
  obtain ⟨a, _, σ, hσ, hlim⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (fun n m ↦ subset_closure (mem_range_self n))
  let v (m : ℕ) : ℂ → Y := Function.extend Subtype.val (a m) (f 0)
  have hv (m : ℕ) : v m ∘ Subtype.val = (a m : K m → Y) :=
    Function.extend_comp Subtype.val_injective _ _
  have hvc (m : ℕ) : ContinuousOn (v m) (K m) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (v m ∘ Subtype.val)
    rw [hv m]
    exact (a m).continuous
  have hwin (m : ℕ) : TendstoUniformlyOn (fun n ↦ f (σ n)) (v m) atTop (K m) := by
    have h := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      (tendsto_pi_nhds.1 hlim m)
    rw [tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace] at h
    have ht : TendstoUniformlyOn (fun n ↦ f (max (σ n) (N m))) (v m) atTop (K m) := by
      rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe, hv m]
      change TendstoUniformly
        (fun n (x : K m) ↦ f (max (σ n) (N m)) x) (a m) atTop at h
      exact h
    exact ht.congr ((hσ.tendsto_atTop.eventually_ge_atTop (N m)).mono
      fun n hn x _ ↦ by rw [max_eq_left hn])
  let idx (x : ℂ) : ℕ := if hx : x ∈ S then Classical.choose (hNhd x hx) else 0
  have hxK (x : ℂ) (hx : x ∈ S) : x ∈ K (idx x) := by
    rw [show idx x = Classical.choose (hNhd x hx) by simp [idx,hx]]
    exact (Classical.choose_spec (hNhd x hx)).1
  have hpoint (x : ℂ) (hx : x ∈ S) :
      Tendsto (fun n ↦ f (σ n) x) atTop (𝓝 (v (idx x) x)) :=
    (hwin (idx x)).tendsto_at (hxK x hx)
  let g (x : ℂ) : Y := v (idx x) x
  have heq (m : ℕ) : EqOn (v m) g (K m) := fun x hx ↦
    tendsto_nhds_unique ((hwin m).tendsto_at hx) (hpoint x (hKS m hx))
  have hnhds (x : ℂ) (hx : x ∈ S) : K (idx x) ∈ 𝓝[S] x := by
    rw [show idx x = Classical.choose (hNhd x hx) by simp [idx,hx]]
    exact (Classical.choose_spec (hNhd x hx)).2
  refine ⟨σ, g, hσ, ?_, ?_⟩
  · intro x hx
    exact (((hvc (idx x)).congr (heq (idx x)).symm) x (hxK x hx)).mono_of_mem_nhdsWithin
      (hnhds x hx)
  · apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    exact ⟨K (idx x), hnhds x hx, (hwin (idx x)).congr_right (heq (idx x))⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_locallyUniformlyOn_subseq_of_compact_neck_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_locallyUniformlyOn_subseq_of_compact_neck_exhaustion
