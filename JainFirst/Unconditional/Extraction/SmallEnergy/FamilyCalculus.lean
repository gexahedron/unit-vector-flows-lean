module

public import JainFirst.Unconditional.Extraction.SmallEnergy.EuclideanFamily
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd

/-!
# Small energy: calculus of convergent families

Bookkeeping for families `f p`, `p : OnePoint ℕ`, converging in `C^n` (TauCeti's
`TendstoContDiffAt` along `atTop`) as `p → ∞`: derivatives and compositions of continuous
linear maps of convergent families converge (`tendstoContDiffAt_fderiv'`,
`tendstoContDiffAt_clm_comp'`), the derivatives of a convergent family are jointly continuous at
`(∞, x)` (`tendsto_onePoint_iteratedFDeriv`), so they are bounded on a compact set for all members
near `∞` (`exists_eventually_bound_iteratedFDeriv`), and pushing a convergent family of fields of
endomorphisms forward by a convergent family of local diffeomorphisms gives a convergent family
(`tendstoContDiffAt_pushforward`). These are the uniformity statements behind McDuff–Salamon,
*J-holomorphic curves*, 2nd ed., Remark 4.3.2 (the constants of the mean-value inequality depend
continuously on the data in `C²`).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Jets

variable {ι E F G D : Type*} {l : Filter ι}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The derivatives of a family converging in `C^(n+1)` converge in `C^n`. -/
theorem tendstoContDiffAt_fderiv' {f : ι → E → F} {f₀ : E → F} {x : E} {n : ℕ}
    (h : TendstoContDiffAt ℝ (n + 1) f f₀ l x) :
    TendstoContDiffAt ℝ n (fun p ↦ fderiv ℝ (f p)) (fderiv ℝ f₀) l x := by
  rw [tendstoContDiffAt_iff]
  intro k hk
  have hc := (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous
  have he (g : E → F) (y : E) :
      continuousMultilinearCurryRightEquiv' ℝ k E F (iteratedFDeriv ℝ (k + 1) g y) =
        iteratedFDeriv ℝ k (fderiv ℝ g) y := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  simpa only [Function.comp_def, he] using
    (hc.tendsto _).comp (h.tendsto_iteratedFDeriv (Nat.succ_le_succ hk))

/-- Compositions of continuous linear maps of two convergent families converge. -/
theorem tendstoContDiffAt_clm_comp' {n : ℕ} {f : ι → D → F →L[ℝ] G} {f₀ : D → F →L[ℝ] G}
    {g : ι → D → E →L[ℝ] F} {g₀ : D → E →L[ℝ] F} {x : D}
    (hf : TendstoContDiffAt ℝ n f f₀ l x) (hg : TendstoContDiffAt ℝ n g g₀ l x)
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ n (f p.1) p.2)
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ n (g p.1) p.2)
    (hf₀ : ContDiffAt ℝ n f₀ x) (hg₀ : ContDiffAt ℝ n g₀ x) :
    TendstoContDiffAt ℝ n (fun p y ↦ (f p y).comp (g p y)) (fun y ↦ (f₀ y).comp (g₀ y)) l x := by
  let B (q : (F →L[ℝ] G) × (E →L[ℝ] F)) := q.1.comp q.2
  have hB : ContDiff ℝ n B := (contDiff_fst.clm_comp contDiff_snd).of_le le_top
  exact (hB.contDiffAt.tendstoContDiffAt_const).comp (hf.prodMk hg hfd hgd hf₀ hg₀)
    (Eventually.of_forall fun _ ↦ hB.contDiffAt) (hfd.and hgd |>.mono fun _ h ↦ h.1.prodMk h.2)
    hB.contDiffAt (hf₀.prodMk hg₀)

end Jets

section OnePoint

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A property holds near `∞` in `OnePoint ℕ` exactly when it holds at `∞` and eventually along
`atTop`. -/
theorem eventually_nhds_infty_iff {P : OnePoint ℕ → Prop} :
    (∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), P p) ↔ P ∞ ∧ ∀ᶠ m : ℕ in atTop, P m := by
  rw [OnePoint.nhds_infty_eq, eventually_sup, eventually_pure, coclosedCompact_eq_cocompact,
    cocompact_eq_cofinite, Nat.cofinite_eq_atTop, eventually_map, and_comm]

/-- The derivatives of a convergent family are jointly continuous at `(∞, x)`. -/
theorem tendsto_onePoint_iteratedFDeriv {f : OnePoint ℕ → E → F} {x : E} {n k : ℕ}
    (hk : k ≤ n) (hf : ContDiffAt ℝ n (f ∞) x)
    (hconv : TendstoContDiffAt ℝ n (fun m : ℕ ↦ f m) (f ∞) atTop x) :
    Tendsto (fun q : OnePoint ℕ × E ↦ iteratedFDeriv ℝ k (f q.1) q.2) (𝓝 (∞, x))
      (𝓝 (iteratedFDeriv ℝ k (f ∞) x)) := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  rw [nhds_prod_eq, OnePoint.nhds_infty_eq, sup_prod, tendsto_sup,
    coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
  constructor
  · rw [← map_id (f := 𝓝 x), prod_map_map_eq, tendsto_map'_iff]
    exact hconv.tendsto_iteratedFDeriv hk
  · rw [pure_prod, tendsto_map'_iff]
    exact (hf.continuousAt_iteratedFDeriv hk').tendsto

/-- **Uniform bounds near `∞`.** The derivatives of order at most `n` of the members of a
convergent family near `∞` are bounded on a compact set by one constant. -/
theorem exists_eventually_bound_iteratedFDeriv {f : OnePoint ℕ → E → F} {Q : Set E} {n : ℕ}
    (hQ : IsCompact Q) (hf : ∀ x ∈ Q, ContDiffAt ℝ n (f ∞) x)
    (hconv : ∀ x ∈ Q, TendstoContDiffAt ℝ n (fun m : ℕ ↦ f m) (f ∞) atTop x) :
    ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ x ∈ Q, ∀ k ≤ n,
      ‖iteratedFDeriv ℝ k (f p) x‖ ≤ C := by
  have hb (k : ℕ) (hk : k ≤ n) : ∃ C, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ x ∈ Q,
      ‖iteratedFDeriv ℝ k (f p) x‖ ≤ C := by
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
    have hc : ContinuousOn (fun x ↦ iteratedFDeriv ℝ k (f ∞) x) Q := fun x hx ↦
      ((hf x hx).continuousAt_iteratedFDeriv hk').continuousWithinAt
    obtain ⟨C, hC⟩ := hQ.exists_bound_of_continuousOn hc
    refine ⟨C + 1, hQ.eventually_forall_of_forall_eventually fun x hx ↦ ?_⟩
    have ht := tendsto_onePoint_iteratedFDeriv hk (hf x hx) (hconv x hx)
    have hlt : ‖iteratedFDeriv ℝ k (f ∞) x‖ < C + 1 := (hC x hx).trans_lt (lt_add_one C)
    exact (ht.norm.eventually (gt_mem_nhds hlt)).mono fun z hz ↦ hz.le
  choose! C hC using hb
  refine ⟨∑ k ∈ Finset.range (n + 1), |C k|, by positivity, ?_⟩
  have hall : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ∀ k ∈ Finset.range (n + 1), ∀ x ∈ Q,
      ‖iteratedFDeriv ℝ k (f p) x‖ ≤ C k :=
    (Finset.eventually_all _).2 fun k hk ↦ hC k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  filter_upwards [hall] with p hp x hx k hk
  have hkr : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  refine (hp k hkr x hx).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _) hkr

end OnePoint

section Pushforward

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}

/-- **Pushforward of a convergent family of endomorphism fields** by a convergent family of
maps `Φ i` with convergent inverses `ψ i`: the fields `DΦ_i(ψ_i y) ∘ G_i(ψ_i y) ∘ Dψ_i(y)`
converge in `C^n` when `Φ i`, `ψ i` converge in `C^(n+1)` and `G i` in `C^n`. -/
theorem tendstoContDiffAt_pushforward {n : ℕ} {Φ : ι → E → F} {Φ₀ : E → F}
    {ψ : ι → F → E} {ψ₀ : F → E} {G : ι → E → E →L[ℝ] E} {G₀ : E → E →L[ℝ] E}
    {s : Set E} {T : Set F} (hs : IsOpen s) (hT : IsOpen T) {y : F} (hy : y ∈ T)
    (hψs : ψ₀ y ∈ s)
    (hΦ : ∀ᶠ i in l, ContDiffOn ℝ (n + 1) (Φ i) s) (hΦ₀ : ContDiffOn ℝ (n + 1) Φ₀ s)
    (hG : ∀ᶠ i in l, ContDiffOn ℝ n (G i) s) (hG₀ : ContDiffOn ℝ n G₀ s)
    (hψ : ∀ᶠ i in l, ContDiffOn ℝ (n + 1) (ψ i) T) (hψ₀ : ContDiffOn ℝ (n + 1) ψ₀ T)
    (hΦc : TendstoContDiffAt ℝ (n + 1) Φ Φ₀ l (ψ₀ y))
    (hGc : TendstoContDiffAt ℝ n G G₀ l (ψ₀ y))
    (hψc : TendstoContDiffAt ℝ (n + 1) ψ ψ₀ l y) :
    TendstoContDiffAt ℝ n
      (fun i w ↦ (fderiv ℝ (Φ i) (ψ i w)).comp ((G i (ψ i w)).comp (fderiv ℝ (ψ i) w)))
      (fun w ↦ (fderiv ℝ Φ₀ (ψ₀ w)).comp ((G₀ (ψ₀ w)).comp (fderiv ℝ ψ₀ w))) l y := by
  have hn : ((n : ℕ) : WithTop ℕ∞) + 1 ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast
  have hn' : ((n : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
    norm_cast; omega
  -- Eventually the inverses send a neighbourhood of `y` into `s`.
  have hψv : ∀ᶠ p in l ×ˢ 𝓝 y, ψ p.1 p.2 ∈ s := hψc.tendsto (hs.mem_nhds hψs)
  have hT' : ∀ᶠ p in l ×ˢ 𝓝 y, p.2 ∈ T := tendsto_snd (hT.mem_nhds hy)
  have hψd : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ (n + 1 : ℕ) (ψ p.1) p.2 := by
    filter_upwards [tendsto_fst.eventually hψ, hT'] with p hp hpT
    exact hp.contDiffAt (hT.mem_nhds hpT)
  have hψ₀d : ContDiffAt ℝ (n + 1 : ℕ) ψ₀ y := hψ₀.contDiffAt (hT.mem_nhds hy)
  -- The three factors.
  have hDΦ : TendstoContDiffAt ℝ n (fun i ↦ fderiv ℝ (Φ i)) (fderiv ℝ Φ₀) l (ψ₀ y) :=
    tendstoContDiffAt_fderiv' hΦc
  have hDΦd : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ n (fderiv ℝ (Φ p.1)) (ψ p.1 p.2) := by
    filter_upwards [tendsto_fst.eventually hΦ, hψv] with p hp hps
    exact (hp.contDiffAt (hs.mem_nhds hps)).fderiv_right hn
  have hDΦ₀ : ContDiffAt ℝ n (fderiv ℝ Φ₀) (ψ₀ y) :=
    (hΦ₀.contDiffAt (hs.mem_nhds hψs)).fderiv_right hn
  have hψn : TendstoContDiffAt ℝ n ψ ψ₀ l y := hψc.of_le (Nat.le_succ n)
  have hψnd : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ n (ψ p.1) p.2 :=
    hψd.mono fun p hp ↦ hp.of_le hn'
  have hψ₀n : ContDiffAt ℝ n ψ₀ y := hψ₀d.of_le hn'
  have h1 : TendstoContDiffAt ℝ n (fun i ↦ fderiv ℝ (Φ i) ∘ ψ i) (fderiv ℝ Φ₀ ∘ ψ₀) l y :=
    hDΦ.comp hψn hDΦd hψnd hDΦ₀ hψ₀n
  have hGd : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ n (G p.1) (ψ p.1 p.2) := by
    filter_upwards [tendsto_fst.eventually hG, hψv] with p hp hps
    exact hp.contDiffAt (hs.mem_nhds hps)
  have hG₀d : ContDiffAt ℝ n G₀ (ψ₀ y) := hG₀.contDiffAt (hs.mem_nhds hψs)
  have h2 : TendstoContDiffAt ℝ n (fun i ↦ G i ∘ ψ i) (G₀ ∘ ψ₀) l y :=
    hGc.comp hψn hGd hψnd hG₀d hψ₀n
  have h3 : TendstoContDiffAt ℝ n (fun i ↦ fderiv ℝ (ψ i)) (fderiv ℝ ψ₀) l y :=
    tendstoContDiffAt_fderiv' hψc
  -- Regularity of the factors near `(l, y)`.
  have h1d : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ n (fderiv ℝ (Φ p.1) ∘ ψ p.1) p.2 :=
    (hDΦd.and hψnd).mono fun p hp ↦ hp.1.comp p.2 hp.2
  have h2d : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ n (G p.1 ∘ ψ p.1) p.2 :=
    (hGd.and hψnd).mono fun p hp ↦ hp.1.comp p.2 hp.2
  have h3d : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ n (fderiv ℝ (ψ p.1)) p.2 :=
    hψd.mono fun p hp ↦ hp.fderiv_right hn
  have h23 := tendstoContDiffAt_clm_comp' h2 h3 h2d h3d (hG₀d.comp y hψ₀n)
    (hψ₀d.fderiv_right hn)
  have h23d : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ n
      (fun w ↦ ((G p.1 ∘ ψ p.1) w).comp (fderiv ℝ (ψ p.1) w)) p.2 :=
    (h2d.and h3d).mono fun p hp ↦ hp.1.clm_comp hp.2
  exact tendstoContDiffAt_clm_comp' h1 h23 h1d h23d (hDΦ₀.comp y hψ₀n)
    ((hG₀d.comp y hψ₀n).clm_comp (hψ₀d.fderiv_right hn))

end Pushforward

end JainFirst.Unconditional.Extraction.SmallEnergy
