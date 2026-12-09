module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Disc-vertex map clauses (A): composition with coordinate changes converging to the identity

Blueprint action `ordinary-low-dimensional-compactification--disc-vertex-map-clauses`.

* `iteratedFDerivWithin_slice`, `joint_within_tendstoUniformlyOn`: a map `Φ` smooth on `Ω ×ˢ s`
  (`Ω` open, `s` with unique derivatives, possibly closed) has slices `z ↦ Φ (q, z)` whose within
  derivatives on `s` depend continuously on `q`, uniformly on compact subsets of `s` (the within
  version of `joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn`).
* `eventually_dist_iteratedFDerivWithin_comp_moving_lt`: the Faa di Bruno estimate
  (`norm_iteratedFDerivWithin_comp_le`) for `(f m - f₀) ∘ θ m` with moving `θ m` whose derivatives
  are bounded uniformly in `m` (the moving version of
  `Extraction.tendstoUniformlyOn_iteratedFDerivWithin_comp`).
* `tendstoUniformlyOn_iteratedFDerivWithin_comp_moving` (**analytic core A**): if `f m → f₀` with
  all within derivatives on `t`, and `θ m = Φ (q m, ·)` with `Φ` smooth on `Ω ×ˢ s` mapping into `t`
  and `q m → p ∈ Ω`, then `f m ∘ θ m → f₀ ∘ Φ (p, ·)` with all within derivatives on `s`, uniformly
  on compacts. Split `f m ∘ θ m - f₀ ∘ θ₀ = (f m - f₀) ∘ θ m + (f₀ ∘ θ m - f₀ ∘ θ₀)`.
* `logSlope = dslope (log (1 + ·)) 0` (`x ↦ log(1 + x)/x`, value `1` at `0`), smooth on the unit
  ball; `coordChange κ (q, ζ) = ζ · logSlope (κπqζ)`, the explicit coordinate change `Θ` of the
  boundary windows: `κπq · Θ(q, ζ) = log(1 + κπqζ)` (`mul_coordChange`), `Θ(0, ζ) = ζ`
  (`coordChange_zero`), jointly smooth on `coordDomain κ = {‖κπqζ‖ < 1}`
  (`contDiffOn_coordChange`), and it preserves the closed upper half-plane for both signs of `q`
  when `κ` is real (`im_coordChange_nonneg`).
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ContDiff Nat Topology Pointwise

namespace JainFirst.Unconditional.DiscVertexMapClauses

set_option autoImplicit false


variable {P F G V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Slice derivative within a product.** For `Φ` smooth on `Ω ×ˢ s` (`Ω` open, `s` with unique
derivatives), the within derivatives of a slice `z ↦ Φ (p, z)` are the restrictions of the within
derivatives of `Φ` to the second factor. -/
theorem iteratedFDerivWithin_slice {Φ : P × F → V} {Ω : Set P} (hΩ : IsOpen Ω) {s : Set F}
    (hs : UniqueDiffOn ℝ s) (hΦ : ContDiffOn ℝ ∞ Φ (Ω ×ˢ s)) {p : P} (hp : p ∈ Ω) {x : F}
    (hx : x ∈ s) (k : ℕ) :
    iteratedFDerivWithin ℝ k (fun z ↦ Φ (p, z)) s x =
      (iteratedFDerivWithin ℝ k Φ (Ω ×ˢ s) (p, x)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ P F) := by
  set g := ContinuousLinearMap.inr ℝ P F
  set a : P × F := (p, 0)
  set V' : Set (P × F) := ((fun q : P ↦ p + q) ⁻¹' Ω) ×ˢ s
  have hV' : UniqueDiffOn ℝ V' :=
    ((hΩ.preimage (continuous_const.add continuous_id)).uniqueDiffOn).prod hs
  have haV : a +ᵥ V' = Ω ×ˢ s := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp only [V', a, mem_prod, mem_preimage, vadd_eq_add, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, neg_zero, zero_add, add_neg_cancel_left]
  have hT : ContDiffOn ℝ ∞ (fun w ↦ Φ (a + w)) V' := by
    refine hΦ.comp (contDiff_const.add contDiff_id).contDiffOn fun w hw ↦ ?_
    rw [← haV]
    exact vadd_mem_vadd_set hw
  have hgV : g ⁻¹' V' = s := by
    ext z
    simp [V', g, hp]
  have hgx : g x ∈ V' := by
    rw [← mem_preimage, hgV]
    exact hx
  have h1 := g.iteratedFDerivWithin_comp_right hT hV' (by rw [hgV]; exact hs) hgx
    (i := k) (by exact_mod_cast le_top)
  rw [hgV] at h1
  have h2 : (fun z ↦ Φ (p, z)) = (fun w ↦ Φ (a + w)) ∘ g := by
    funext z
    simp [a, g]
  rw [h2, h1, iteratedFDerivWithin_comp_add_left, haV]
  simp [a, g]

/-- **Joint smoothness within a product.** If `Φ` is smooth on `Ω ×ˢ s` and `q n → p ∈ Ω`, the within
derivatives of the slices `z ↦ Φ (q n, z)` converge to those of `z ↦ Φ (p, z)` uniformly on every
compact `K ⊆ s`. -/
theorem joint_within_tendstoUniformlyOn {Φ : P × F → V} {Ω : Set P} (hΩ : IsOpen Ω) {s : Set F}
    (hs : UniqueDiffOn ℝ s) (hΦ : ContDiffOn ℝ ∞ Φ (Ω ×ˢ s)) {q : ℕ → P} {p : P}
    (hq : Tendsto q atTop (𝓝 p)) (hp : p ∈ Ω) {K : Set F} (hK : IsCompact K) (hKs : K ⊆ s)
    (k : ℕ) :
    TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ Φ (q n, z)) s)
      (iteratedFDerivWithin ℝ k (fun z ↦ Φ (p, z)) s) atTop K := by
  let g := ContinuousMultilinearMap.compContinuousLinearMapL (F := V)
    (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ P F)
  let A := g ∘ iteratedFDerivWithin ℝ k Φ (Ω ×ˢ s)
  have hT : UniqueDiffOn ℝ (Ω ×ˢ s) := hΩ.uniqueDiffOn.prod hs
  have hA : ContinuousOn A (Ω ×ˢ s) :=
    g.continuous.comp_continuousOn (hΦ.continuousOn_iteratedFDerivWithin (by simp) hT)
  have he : ∀ᶠ n in atTop, q n ∈ Ω := hq.eventually (hΩ.mem_nhds hp)
  have hc : TendstoUniformlyOn (fun n z ↦ A (q n, z)) (fun z ↦ A (p, z)) atTop K := by
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hmem : ∀ᶠ v : ℕ × F in atTop ×ˢ 𝓝[K] z, (q v.1, v.2) ∈ Ω ×ˢ s :=
      (he.prod_mk (self_mem_nhdsWithin : K ∈ 𝓝[K] z)).mono fun v hv ↦ ⟨hv.1, hKs hv.2⟩
    have hmem' : ∀ᶠ v : ℕ × F in atTop ×ˢ 𝓝[K] z, (p, v.2) ∈ Ω ×ˢ s :=
      (he.prod_mk (self_mem_nhdsWithin : K ∈ 𝓝[K] z)).mono fun v hv ↦ ⟨hp, hKs hv.2⟩
    have hp' : Tendsto (fun v : ℕ × F ↦ (q v.1, v.2)) (atTop ×ˢ 𝓝[K] z) (𝓝[Ω ×ˢ s] (p, z)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hq.comp tendsto_fst).prodMk_nhds
        (tendsto_snd.mono_right nhdsWithin_le_nhds), hmem⟩
    have ht : Tendsto (fun v : ℕ × F ↦ (p, v.2)) (atTop ×ˢ 𝓝[K] z) (𝓝[Ω ×ˢ s] (p, z)) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
        (tendsto_snd.mono_right nhdsWithin_le_nhds), hmem'⟩
    have h := (hA (p, z) ⟨hp, hKs hz⟩).tendsto
    exact ((h.comp ht).prodMk_nhds (h.comp hp')).mono_right (nhds_le_uniformity _)
  refine (hc.congr (he.mono fun n hn z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact (iteratedFDerivWithin_slice hΩ hs hΦ hn (hKs hz) k).symm
  · exact (iteratedFDerivWithin_slice hΩ hs hΦ hp (hKs hz) k).symm

/-- **Moving precomposition, the difference term.** If `f m → f₀` with all within derivatives
uniformly on `L`, and the maps `θ m` send `s` into `t` and `K` into `L` with derivatives up to order
`k` bounded on `K` uniformly in `m`, then the `k`-th within derivatives of `f m ∘ θ m` and of
`f₀ ∘ θ m` become uniformly close on `K`. -/
theorem eventually_dist_iteratedFDerivWithin_comp_moving_lt {f : ℕ → G → V} {f₀ : G → V}
    {θ : ℕ → F → G} {s : Set F} {t L : Set G} {K : Set F} (hKs : K ⊆ s)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hst : ∀ᶠ m in atTop, MapsTo (θ m) s t) (hθ : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (θ m) s)
    (hKL : ∀ᶠ m in atTop, MapsTo (θ m) K L) (k : ℕ) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ᶠ m in atTop, ∀ i ≤ k, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i (θ m) s x‖ ≤ D)
    (hf : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (f m) t) (hf₀ : ContDiffOn ℝ ∞ f₀ t)
    (hconv : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (f m) t)
      (iteratedFDerivWithin ℝ i f₀ t) atTop L) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ K,
      dist (iteratedFDerivWithin ℝ k (f₀ ∘ θ m) s x)
        (iteratedFDerivWithin ℝ k (f m ∘ θ m) s x) < ε := by
  intro ε hε
  have hden : 0 < (k ! : ℝ) * D ^ k + 1 := by positivity
  set δ := ε / ((k ! : ℝ) * D ^ k + 1) with hδdef
  have hδ : 0 < δ := div_pos hε hden
  have hall : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (k + 1), ∀ z ∈ L,
      dist (iteratedFDerivWithin ℝ i f₀ t z) (iteratedFDerivWithin ℝ i (f m) t z) < δ := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact Metric.tendstoUniformlyOn_iff.1 (hconv i) δ hδ
  filter_upwards [hall, hf, hst, hθ, hKL, hD] with m hm hfm hstm hθm hKLm hDm x hx
  have hxs := hKs hx
  have hdiff : ContDiffOn ℝ ∞ (f m - f₀) t := hfm.sub hf₀
  have heq : iteratedFDerivWithin ℝ k (f m ∘ θ m) s x - iteratedFDerivWithin ℝ k (f₀ ∘ θ m) s x =
      iteratedFDerivWithin ℝ k ((f m - f₀) ∘ θ m) s x := by
    rw [← iteratedFDerivWithin_sub_apply
      (((hfm.comp hθm hstm).contDiffWithinAt hxs).of_le (by simp))
      (((hf₀.comp hθm hstm).contDiffWithinAt hxs).of_le (by simp)) hs hxs]
    rfl
  have hbound := norm_iteratedFDerivWithin_comp_le hdiff hθm (n := k) (by simp) ht hs hstm hxs
    (C := δ) (D := D) (fun i hi ↦ ?_) (fun i hi1 hi ↦ ?_)
  · rw [dist_eq_norm, norm_sub_rev, heq]
    calc ‖iteratedFDerivWithin ℝ k ((f m - f₀) ∘ θ m) s x‖ ≤ k ! * δ * D ^ k := hbound
      _ = δ * ((k ! : ℝ) * D ^ k) := by ring
      _ < δ * ((k ! : ℝ) * D ^ k + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := by rw [hδdef, div_mul_cancel₀ _ hden.ne']
  · have hθx : θ m x ∈ t := hstm hxs
    rw [iteratedFDerivWithin_sub_apply ((hfm.contDiffWithinAt hθx).of_le (by simp))
      ((hf₀.contDiffWithinAt hθx).of_le (by simp)) ht hθx, ← dist_eq_norm, dist_comm]
    exact (hm i (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) (θ m x) (hKLm hx)).le
  · exact (hDm i hi x hx).trans (le_self_pow₀ hD1 (by omega))

/-- **Moving precomposition (analytic core A).** Let `Φ` be smooth on `Ω ×ˢ s` (`Ω` open), mapping
`Ω ×ˢ s` into `t` and `Ω ×ˢ K` into `L`, and let `q m → p ∈ Ω`. If `f m → f₀` together with all
within derivatives on `t`, uniformly on `L`, then `f m ∘ Φ (q m, ·) → f₀ ∘ Φ (p, ·)` together with
all within derivatives on `s`, uniformly on the compact set `K ⊆ s`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_comp_moving {f : ℕ → G → V} {f₀ : G → V}
    {Φ : P × F → G} {Ω : Set P} (hΩ : IsOpen Ω) {s : Set F} {t L : Set G} {K : Set F}
    (hK : IsCompact K) (hKs : K ⊆ s) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hΦ : ContDiffOn ℝ ∞ Φ (Ω ×ˢ s)) (hΦt : MapsTo Φ (Ω ×ˢ s) t)
    (hΦL : ∀ q ∈ Ω, ∀ x ∈ K, Φ (q, x) ∈ L)
    {q : ℕ → P} {p : P} (hq : Tendsto q atTop (𝓝 p)) (hp : p ∈ Ω)
    (hf : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (f m) t) (hf₀ : ContDiffOn ℝ ∞ f₀ t)
    (hconv : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i (f m) t)
      (iteratedFDerivWithin ℝ i f₀ t) atTop L) (k : ℕ) :
    TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ k (fun x ↦ f m (Φ (q m, x))) s)
      (iteratedFDerivWithin ℝ k (fun x ↦ f₀ (Φ (p, x))) s) atTop K := by
  have he : ∀ᶠ m in atTop, q m ∈ Ω := hq.eventually (hΩ.mem_nhds hp)
  have hslice : ∀ r ∈ Ω, ContDiffOn ℝ ∞ (fun x ↦ Φ (r, x)) s ∧ MapsTo (fun x ↦ Φ (r, x)) s t :=
    fun r hr ↦ ⟨hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦ ⟨hr, hx⟩,
      fun x hx ↦ hΦt ⟨hr, hx⟩⟩
  -- Uniform bounds on the derivatives of the moving coordinate changes.
  obtain ⟨D, hD1, hD⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ m in atTop, ∀ i ≤ k, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ i (fun x ↦ Φ (q m, x)) s x‖ ≤ D := by
    have hb : ∀ i : ℕ, ∃ C, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ i (fun x ↦ Φ (p, x)) s x‖ ≤ C :=
      fun i ↦ hK.exists_bound_of_continuousOn
        (((hslice p hp).1.continuousOn_iteratedFDerivWithin (by simp) hs).mono hKs)
    choose C hC using hb
    refine ⟨max 1 (∑ i ∈ Finset.range (k + 1), (|C i| + 1)), le_max_left _ _, ?_⟩
    have hall : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (k + 1), ∀ x ∈ K,
        dist (iteratedFDerivWithin ℝ i (fun x ↦ Φ (p, x)) s x)
          (iteratedFDerivWithin ℝ i (fun x ↦ Φ (q m, x)) s x) < 1 := by
      rw [Filter.eventually_all_finset]
      intro i _
      exact Metric.tendstoUniformlyOn_iff.1
        (joint_within_tendstoUniformlyOn hΩ hs hΦ hq hp hK hKs i) 1 one_pos
    filter_upwards [hall] with m hm i hi x hx
    have hik : i ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    have h1 := hm i hik x hx
    rw [dist_eq_norm] at h1
    calc ‖iteratedFDerivWithin ℝ i (fun x ↦ Φ (q m, x)) s x‖
        ≤ ‖iteratedFDerivWithin ℝ i (fun x ↦ Φ (p, x)) s x‖ +
          ‖iteratedFDerivWithin ℝ i (fun x ↦ Φ (p, x)) s x -
            iteratedFDerivWithin ℝ i (fun x ↦ Φ (q m, x)) s x‖ := by
          have h := norm_le_insert' (iteratedFDerivWithin ℝ i (fun x ↦ Φ (q m, x)) s x)
            (iteratedFDerivWithin ℝ i (fun x ↦ Φ (p, x)) s x)
          rwa [norm_sub_rev (iteratedFDerivWithin ℝ i (fun x ↦ Φ (q m, x)) s x)] at h
      _ ≤ |C i| + 1 := add_le_add ((hC i x hx).trans (le_abs_self _)) h1.le
      _ ≤ ∑ j ∈ Finset.range (k + 1), (|C j| + 1) :=
        Finset.single_le_sum (f := fun j ↦ |C j| + 1) (fun j _ ↦ by positivity) hik
      _ ≤ _ := le_max_right _ _
  -- The two terms.
  have h1 := eventually_dist_iteratedFDerivWithin_comp_moving_lt (f := f) (f₀ := f₀)
    (θ := fun m x ↦ Φ (q m, x)) hKs hs ht (he.mono fun m hm ↦ (hslice _ hm).2)
    (he.mono fun m hm ↦ (hslice _ hm).1) (he.mono fun m hm x hx ↦ hΦL _ hm x hx) k hD1 hD hf hf₀
    hconv
  have h2 := joint_within_tendstoUniformlyOn (Φ := fun r : P × F ↦ f₀ (Φ r)) hΩ hs
    (hf₀.comp hΦ hΦt) hq hp hK hKs k
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.1 h2 (ε / 2) (half_pos hε)] with m hm1 hm2 x hx
  calc dist (iteratedFDerivWithin ℝ k (fun x ↦ f₀ (Φ (p, x))) s x)
        (iteratedFDerivWithin ℝ k (fun x ↦ f m (Φ (q m, x))) s x)
      ≤ dist (iteratedFDerivWithin ℝ k (fun x ↦ f₀ (Φ (p, x))) s x)
          (iteratedFDerivWithin ℝ k (fun x ↦ f₀ (Φ (q m, x))) s x) +
        dist (iteratedFDerivWithin ℝ k (fun x ↦ f₀ (Φ (q m, x))) s x)
          (iteratedFDerivWithin ℝ k (fun x ↦ f m (Φ (q m, x))) s x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hm2 x hx) (hm1 x hx)
    _ = ε := add_halves ε


/-! ### The explicit coordinate change -/


/-- The divided logarithm `x ↦ log (1 + x) / x`, with its removable value `1` at `0`. -/
def logSlope : ℂ → ℂ := dslope (fun x : ℂ ↦ Complex.log (1 + x)) 0

theorem one_add_mem_slitPlane {x : ℂ} (hx : ‖x‖ < 1) : 1 + x ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have h := abs_re_le_norm x
  rw [add_re, one_re]
  linarith [neg_abs_le x.re]

theorem one_add_re_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1 + x).re := by
  have h := abs_re_le_norm x
  rw [add_re, one_re]
  linarith [neg_abs_le x.re]

theorem hasDerivAt_log_one_add : HasDerivAt (fun x : ℂ ↦ Complex.log (1 + x)) 1 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).const_add 1).clog (by simp)
  simpa using h

theorem logSlope_zero : logSlope 0 = 1 := by
  rw [logSlope, dslope_same, hasDerivAt_log_one_add.deriv]

theorem mul_logSlope (x : ℂ) : x * logSlope x = Complex.log (1 + x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [logSlope, dslope_of_ne _ hx, slope_def_field]
    simp only [add_zero, Complex.log_one, sub_zero]
    field_simp

theorem contDiffOn_logSlope : ContDiffOn ℝ ∞ logSlope (ball (0 : ℂ) 1) := by
  have hd : DifferentiableOn ℂ (fun x : ℂ ↦ Complex.log (1 + x)) (ball 0 1) := fun x hx ↦
    ((differentiableAt_const _).add differentiableAt_id).clog
      (one_add_mem_slitPlane (mem_ball_zero_iff.1 hx)) |>.differentiableWithinAt
  have hs : DifferentiableOn ℂ logSlope (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hd
  exact (hs.contDiffOn isOpen_ball).restrict_scalars ℝ

/-- **The coordinate change** of the boundary window of scale `π q` and centre `κ`, in the upper
half-plane coordinate `ζ` of the disc: `Θ(q, ζ) = ζ · log(1 + κπqζ)/(κπqζ)`, i.e.
`log(1 + κπqζ)/(κπq)` for `q ≠ 0` and `ζ` at `q = 0`. -/
def coordChange (κ : ℂ) (p : ℝ × ℂ) : ℂ := p.2 * logSlope (κ * Real.pi * p.1 * p.2)

/-- The open set of `(q, ζ)` on which the coordinate change is smooth. -/
def coordDomain (κ : ℂ) : Set (ℝ × ℂ) := {p | ‖κ * Real.pi * p.1 * p.2‖ < 1}

theorem contDiff_coordInner (κ : ℂ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ κ * Real.pi * (p.1 : ℂ) * p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact (contDiff_const.mul h1).mul contDiff_snd

theorem isOpen_coordDomain (κ : ℂ) : IsOpen (coordDomain κ) :=
  isOpen_lt ((contDiff_coordInner κ).continuous.norm) continuous_const

theorem contDiffOn_coordChange (κ : ℂ) : ContDiffOn ℝ ∞ (coordChange κ) (coordDomain κ) := by
  have h := contDiffOn_logSlope.comp (s := coordDomain κ) (contDiff_coordInner κ).contDiffOn
    (fun p (hp : p ∈ coordDomain κ) ↦ mem_ball_zero_iff.2 hp)
  exact contDiff_snd.contDiffOn.mul h

theorem coordChange_zero (κ : ℂ) (ζ : ℂ) : coordChange κ (0, ζ) = ζ := by
  simp [coordChange, logSlope_zero]

theorem mem_coordDomain_zero (κ : ℂ) (ζ : ℂ) : ((0 : ℝ), ζ) ∈ coordDomain κ := by
  simp [coordDomain]

/-- The defining identity `κπq · Θ(q, ζ) = log(1 + κπqζ)`. -/
theorem mul_coordChange (κ : ℂ) (q : ℝ) (ζ : ℂ) :
    κ * Real.pi * q * coordChange κ (q, ζ) = Complex.log (1 + κ * Real.pi * q * ζ) := by
  rw [← mul_logSlope, coordChange]
  ring

/-- **The coordinate change preserves the closed upper half-plane**, for both signs of `q`. -/
theorem im_coordChange_nonneg {κ : ℂ} (hκ : κ.im = 0) {q : ℝ} {ζ : ℂ} (hζ : 0 ≤ ζ.im)
    (hp : (q, ζ) ∈ coordDomain κ) : 0 ≤ (coordChange κ (q, ζ)).im := by
  set x : ℂ := κ * Real.pi * q * ζ with hx
  by_cases hx0 : x = 0
  · have h : coordChange κ (q, ζ) = ζ := by
      simp only [coordChange]
      rw [← hx, hx0, logSlope_zero, mul_one]
    rw [h]
    exact hζ
  · set c : ℝ := κ.re * Real.pi * q with hc
    have hcc : κ * Real.pi * q = (c : ℂ) := by
      apply Complex.ext <;> simp [hc, hκ]
    have hc0 : c ≠ 0 := by
      intro h0
      apply hx0
      rw [hx, hcc, h0]
      simp
    have heq : coordChange κ (q, ζ) = Complex.log (1 + x) / (c : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.2 hc0), mul_comm, ← hcc, mul_coordChange]
    have him : (coordChange κ (q, ζ)).im = (1 + x).arg / c := by
      rw [heq, Complex.div_ofReal_im, Complex.log_im]
    have hxim : (1 + x).im = c * ζ.im := by
      rw [hx, hcc]
      simp
    have hre : 0 < (1 + x).re := one_add_re_pos hp
    rw [him]
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · rcases (mul_nonpos_of_nonpos_of_nonneg hneg.le hζ).lt_or_eq with hlt | heq0
      · exact div_nonneg_of_nonpos (arg_neg_iff.2 (hxim ▸ hlt)).le hneg.le
      · have h0 : (1 + x).arg = 0 := arg_eq_zero_iff.2 ⟨hre.le, hxim.trans heq0⟩
        rw [h0, zero_div]
    · exact div_nonneg (arg_nonneg_iff.2 (hxim ▸ mul_nonneg hpos.le hζ)) hpos.le

end JainFirst.Unconditional.DiscVertexMapClauses
