module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt

/-!
# Small energy, boundary: extension by reflection across a hyperplane

Data that are `Cⁿ` only up to the hyperplane `{τ = 0}` from the side `{τ ≥ 0}` extend to a
neighbourhood of that side by the reflection extension of Hestenes and Seeley (M. R. Hestenes,
*Extension of the range of a differentiable function*, Duke Math. J. 8 (1941); R. T. Seeley,
*Extension of C^∞ functions defined in a half space*, Proc. AMS 15 (1964), with finitely many
terms):
`Ef(x) = f(x)` for `τ x ≥ 0` and `Ef(x) = ∑ₖ aₖ f(x + (cₖ - 1) τ(x) e)` for `τ x < 0`, where
`τ e = 1`, every `cₖ ≤ 0` (so the reflected points lie on the side `τ ≥ 0`) and the moment
conditions `∑ₖ aₖ cₖ^j = 1` hold for `j ≤ n` (`ReflectMoments`).

This is the infrastructure needed to read one-sided data in the boundary argument of
McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (ii) and Remark 4.3.2, whose proof
uses the data on a neighbourhood of the boundary.

* `sum_smul_compContinuousLinearMap_heightScale`: the moment conditions make the two one-sided
  Taylor series agree on the hyperplane (multilinear expansion, `MultilinearMap.map_add_univ`).
* `hasFTaylorSeriesUpToOn_reflectExt`, `contDiffOn_reflectExt`: `Ef` is `Cⁿ` on every set `Ω`
  whose part `τ ≥ 0` lies in the domain `W` of `f` and whose part `τ ≤ 0` is reflected into `W`.
* `tendstoContDiffAt_reflectExt`: if the derivatives within `W` of a family converge
  continuously, the extensions converge in `Cⁿ` (TauCeti's `TendstoContDiffAt`) at every point of
  an open such `Ω`.
* `tendsto_prod_nhdsWithin_of_tendstoUniformlyOn`: uniform convergence on a neighbourhood within
  `W` gives continuous convergence within `W`.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Reflection

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- Scaling of the height `τ` along `e`: `x ↦ x + ((c - 1) τ x) e`. For `τ e = 1` it multiplies
the height by `c` and fixes the hyperplane `τ = 0`. -/
def heightScale (τ : X →L[ℝ] ℝ) (e : X) (c : ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + (c - 1) • τ.smulRight e

theorem heightScale_apply (τ : X →L[ℝ] ℝ) (e : X) (c : ℝ) (x : X) :
    heightScale τ e c x = x + ((c - 1) * τ x) • e := by
  simp [heightScale, mul_smul]

theorem heightScale_height {τ : X →L[ℝ] ℝ} {e : X} (he : τ e = 1) (c : ℝ) (x : X) :
    τ (heightScale τ e c x) = c * τ x := by
  rw [heightScale_apply, map_add, map_smul, he, smul_eq_mul]
  ring

theorem heightScale_of_height_eq_zero (τ : X →L[ℝ] ℝ) (e : X) (c : ℝ) {x : X}
    (hx : τ x = 0) : heightScale τ e c x = x := by
  simp [heightScale_apply, hx]

/-- **The reflection extension**: `f` on `τ ≥ 0`, `∑ₖ aₖ f(heightScale cₖ x)` on `τ < 0`. -/
def reflectExt (τ : X →L[ℝ] ℝ) (e : X) (a c : ι → ℝ) (f : X → F) (x : X) : F :=
  if 0 ≤ τ x then f x else ∑ k, a k • f (heightScale τ e (c k) x)

/-- The moment conditions `∑ₖ aₖ cₖ^j = 1` for `j ≤ n`. -/
def ReflectMoments (a c : ι → ℝ) (n : ℕ) : Prop :=
  ∀ j ≤ n, ∑ k, a k * c k ^ j = 1

theorem ReflectMoments.mono {a c : ι → ℝ} {n m : ℕ} (h : ReflectMoments a c n) (hmn : m ≤ n) :
    ReflectMoments a c m :=
  fun j hj ↦ h j (hj.trans hmn)

theorem ReflectMoments.sum_eq_one {a c : ι → ℝ} {n : ℕ} (h : ReflectMoments a c n) :
    ∑ k, a k = 1 := by
  simpa using h 0 (Nat.zero_le n)

/-- **The two one-sided Taylor coefficients agree on the hyperplane.** Under the moment
conditions up to order `m`, `∑ₖ aₖ A(heightScale cₖ ·, …, heightScale cₖ ·) = A` for every
continuous `m`-linear map `A`. -/
theorem sum_smul_compContinuousLinearMap_heightScale (τ : X →L[ℝ] ℝ) (e : X) {a c : ι → ℝ} {m : ℕ} (hm : ReflectMoments a c m)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ X) F) :
    ∑ k, a k • A.compContinuousLinearMap (fun _ ↦ heightScale τ e (c k)) = A := by
  classical
  ext v
  set w : Fin m → X := fun i ↦ τ (v i) • e with hw
  set v' : Fin m → X := fun i ↦ v i - w i with hv'
  have hexp (t : ℝ) : A (v' + t • w) =
      ∑ s : Finset (Fin m), t ^ s.card • A (s.piecewise w v') := by
    rw [add_comm, A.map_add_univ]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : s.piecewise (t • w) v' =
        s.piecewise (fun i ↦ t • s.piecewise w v' i) (s.piecewise w v') := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [hs, A.map_piecewise_smul, Finset.prod_const]
  have hR (k : ι) : (fun i ↦ heightScale τ e (c k) (v i)) = v' + c k • w := by
    funext i
    simp only [heightScale_apply, Pi.add_apply, Pi.smul_apply, hv', hw, smul_smul, sub_mul,
      one_mul, sub_smul]
    abel
  have hv : v' + (1 : ℝ) • w = v := by
    funext i
    simp [hv']
  calc (∑ k, a k • A.compContinuousLinearMap (fun _ ↦ heightScale τ e (c k))) v
      = ∑ k, a k • A (v' + c k • w) := by
        simp only [sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          hR]
    _ = ∑ s : Finset (Fin m), (∑ k, a k * c k ^ s.card) • A (s.piecewise w v') := by
        simp only [hexp, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = ∑ s : Finset (Fin m), (1 : ℝ) ^ s.card • A (s.piecewise w v') := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hm s.card ((Finset.card_le_univ s).trans (by simp)), one_pow]
    _ = A v := by rw [← hexp, hv]

/-- A finite sum of maps with Taylor series has the sum of the series as Taylor series. -/
theorem hasFTaylorSeriesUpToOn_finset_sum {n : WithTop ℕ∞} {κ : Type*} (S : Finset κ)
    {s : Set X} {f : κ → X → F} {p : κ → X → FormalMultilinearSeries ℝ X F}
    (h : ∀ k ∈ S, HasFTaylorSeriesUpToOn n (f k) (p k) s) :
    HasFTaylorSeriesUpToOn n (fun x ↦ ∑ k ∈ S, f k x) (fun x m ↦ ∑ k ∈ S, p k x m) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun x _ ↦ by simp, fun m _ x _ ↦ ?_, fun m _ ↦ continuousOn_const⟩
    simp only [Finset.sum_empty]
    convert hasFDerivWithinAt_const (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ X) F) x s
    ext
    simp
  | insert k S hk ih =>
    have h1 := h k (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ((h1.add h2).congr fun x _ ↦ ?_).congr_series fun m _ x _ ↦ ?_
    · simp [Finset.sum_insert hk]
    · simp only [Finset.sum_insert hk]
      rfl

/-- **Gluing Taylor series** along two sets, each of which stays away from the points of the
other that it does not contain. -/
theorem hasFTaylorSeriesUpToOn_union_of_notMem_closure {n : WithTop ℕ∞} {f : X → F}
    {P : X → FormalMultilinearSeries ℝ X F} {s t : Set X}
    (hs : HasFTaylorSeriesUpToOn n f P s) (ht : HasFTaylorSeriesUpToOn n f P t)
    (hst : ∀ x ∈ s, x ∉ t → x ∉ closure t) (hts : ∀ x ∈ t, x ∉ s → x ∉ closure s) :
    HasFTaylorSeriesUpToOn n f P (s ∪ t) where
  zero_eq x hx := hx.elim (hs.zero_eq x) (ht.zero_eq x)
  fderivWithin m hm x hx := by
    have h1 : HasFDerivWithinAt (P · m) (P x m.succ).curryLeft s x := by
      by_cases hxs : x ∈ s
      · exact hs.fderivWithin m hm x hxs
      · exact HasFDerivWithinAt.of_notMem_closure (hts x (hx.resolve_left hxs) hxs)
    have h2 : HasFDerivWithinAt (P · m) (P x m.succ).curryLeft t x := by
      by_cases hxt : x ∈ t
      · exact ht.fderivWithin m hm x hxt
      · exact HasFDerivWithinAt.of_notMem_closure (hst x (hx.resolve_right hxt) hxt)
    exact h1.union h2
  cont m hm x hx := by
    have h1 : ContinuousWithinAt (P · m) s x := by
      by_cases hxs : x ∈ s
      · exact hs.cont m hm x hxs
      · exact continuousWithinAt_of_notMem_closure (hts x (hx.resolve_left hxs) hxs)
    have h2 : ContinuousWithinAt (P · m) t x := by
      by_cases hxt : x ∈ t
      · exact ht.cont m hm x hxt
      · exact continuousWithinAt_of_notMem_closure (hst x (hx.resolve_right hxt) hxt)
    exact h1.union h2

/-- The Taylor series of the reflected sum. -/
def reflectSumSeries (τ : X →L[ℝ] ℝ) (e : X) (a c : ι → ℝ)
    (p : X → FormalMultilinearSeries ℝ X F) (x : X) : FormalMultilinearSeries ℝ X F :=
  fun m ↦ ∑ k, a k •
    (p (heightScale τ e (c k) x) m).compContinuousLinearMap (fun _ ↦ heightScale τ e (c k))

/-- The Taylor series of the reflection extension. -/
def reflectSeries (τ : X →L[ℝ] ℝ) (e : X) (a c : ι → ℝ)
    (p : X → FormalMultilinearSeries ℝ X F) (x : X) : FormalMultilinearSeries ℝ X F :=
  if 0 ≤ τ x then p x else reflectSumSeries τ e a c p x

variable {τ : X →L[ℝ] ℝ} {e : X} {a c : ι → ℝ}

/-- On the hyperplane both Taylor series agree up to the order of the moment conditions. -/
theorem reflectSumSeries_of_height_eq_zero {n : ℕ} (hm : ReflectMoments a c n)
    (p : X → FormalMultilinearSeries ℝ X F) {x : X} (hx : τ x = 0) {m : ℕ} (hmn : m ≤ n) :
    reflectSumSeries τ e a c p x m = p x m := by
  simp only [reflectSumSeries, heightScale_of_height_eq_zero τ e _ hx]
  exact sum_smul_compContinuousLinearMap_heightScale τ e (hm.mono hmn) _

theorem reflectSeries_eq_reflectSumSeries {n : ℕ} (hm : ReflectMoments a c n)
    (p : X → FormalMultilinearSeries ℝ X F) {x : X} (hx : τ x ≤ 0) {m : ℕ} (hmn : m ≤ n) :
    reflectSeries τ e a c p x m = reflectSumSeries τ e a c p x m := by
  unfold reflectSeries
  split_ifs with h
  · exact (reflectSumSeries_of_height_eq_zero hm p (le_antisymm hx h) hmn).symm
  · rfl

/-- The reflected sum agrees with the extension on the side `τ ≤ 0`. -/
theorem reflectExt_eq_sum (hm : ReflectMoments a c 0) (f : X → F) {x : X} (hx : τ x ≤ 0) :
    reflectExt τ e a c f x = ∑ k, a k • f (heightScale τ e (c k) x) := by
  unfold reflectExt
  split_ifs with h
  · have h0 : τ x = 0 := le_antisymm hx h
    simp only [heightScale_of_height_eq_zero τ e _ h0, ← Finset.sum_smul, hm.sum_eq_one,
      one_smul]
  · rfl

/-- **The reflection extension has a Taylor series** on every set `Ω` whose part `τ ≥ 0` lies in
the domain `W` of `f` and whose part `τ ≤ 0` is reflected into `W`. -/
theorem hasFTaylorSeriesUpToOn_reflectExt {n : ℕ} (hm : ReflectMoments a c n)
    {f : X → F} {p : X → FormalMultilinearSeries ℝ X F} {W Ω : Set X}
    (hp : HasFTaylorSeriesUpToOn n f p W) (hpos : ∀ x ∈ Ω, 0 ≤ τ x → x ∈ W)
    (hneg : ∀ x ∈ Ω, τ x ≤ 0 → ∀ k, heightScale τ e (c k) x ∈ W) :
    HasFTaylorSeriesUpToOn n (reflectExt τ e a c f) (reflectSeries τ e a c p) Ω := by
  set Ωp := Ω ∩ {x | 0 ≤ τ x} with hΩp
  set Ωn := Ω ∩ {x | τ x ≤ 0} with hΩn
  have hΩ : Ω = Ωp ∪ Ωn := by
    ext x
    refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h' ↦ h'.1) (fun h' ↦ h'.1)⟩
    rcases le_total 0 (τ x) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  have hsum : HasFTaylorSeriesUpToOn n (fun x ↦ ∑ k, a k • f (heightScale τ e (c k) x))
      (reflectSumSeries τ e a c p) Ωn := by
    refine hasFTaylorSeriesUpToOn_finset_sum Finset.univ fun k _ ↦ ?_
    have h := ((hp.compContinuousLinearMap (heightScale τ e (c k))).continuousLinearMap_comp
      (a k • ContinuousLinearMap.id ℝ F)).mono (t := Ωn) fun x hx ↦ hneg x hx.1 hx.2 k
    refine (h.congr fun x _ ↦ ?_).congr_series fun m _ x _ ↦ ?_
    · simp
    · ext v
      simp
  have hp' : HasFTaylorSeriesUpToOn n (reflectExt τ e a c f) (reflectSeries τ e a c p) Ωp := by
    refine ((hp.mono (t := Ωp) fun x hx ↦ hpos x hx.1 hx.2).congr fun x hx ↦ ?_).congr_series
      fun m _ x hx ↦ ?_
    · have h0 : 0 ≤ τ x := hx.2
      simp [reflectExt, h0]
    · have h0 : 0 ≤ τ x := hx.2
      simp [reflectSeries, h0]
  have hn' : HasFTaylorSeriesUpToOn n (reflectExt τ e a c f) (reflectSeries τ e a c p) Ωn := by
    refine (hsum.congr fun x hx ↦ reflectExt_eq_sum (hm.mono (Nat.zero_le n)) f hx.2).congr_series
      fun m hmn x hx ↦ ?_
    exact (reflectSeries_eq_reflectSumSeries hm p hx.2 (by exact_mod_cast hmn)).symm
  rw [hΩ]
  refine hasFTaylorSeriesUpToOn_union_of_notMem_closure hp' hn' (fun x hx hxn ↦ ?_)
    (fun x hx hxp ↦ ?_)
  · have hτ : 0 < τ x := by
      by_contra h
      exact hxn ⟨hx.1, not_lt.1 h⟩
    intro hcl
    have hc : closure Ωn ⊆ {x | τ x ≤ 0} :=
      closure_minimal inter_subset_right (isClosed_le τ.continuous continuous_const)
    exact absurd (hc hcl) (not_le.2 hτ)
  · have hτ : τ x < 0 := by
      by_contra h
      exact hxp ⟨hx.1, not_lt.1 h⟩
    intro hcl
    have hc : closure Ωp ⊆ {x | 0 ≤ τ x} :=
      closure_minimal inter_subset_right (isClosed_le continuous_const τ.continuous)
    exact absurd (hc hcl) (not_le.2 hτ)

/-- **The reflection extension is `Cⁿ`** on every set `Ω` whose part `τ ≥ 0` lies in `W` and
whose part `τ ≤ 0` is reflected into `W`. -/
theorem contDiffOn_reflectExt {n : ℕ} (hm : ReflectMoments a c n) {f : X → F}
    {W Ω : Set X} (hW : UniqueDiffOn ℝ W) (hf : ContDiffOn ℝ n f W)
    (hpos : ∀ x ∈ Ω, 0 ≤ τ x → x ∈ W)
    (hneg : ∀ x ∈ Ω, τ x ≤ 0 → ∀ k, heightScale τ e (c k) x ∈ W) :
    ContDiffOn ℝ n (reflectExt τ e a c f) Ω :=
  (hasFTaylorSeriesUpToOn_reflectExt hm (hf.ftaylorSeriesWithin hW) hpos hneg).contDiffOn

/-- On an open set the derivatives of the extension are the coefficients of its Taylor series. -/
theorem iteratedFDeriv_reflectExt {n : ℕ} (hm : ReflectMoments a c n)
    {f : X → F} {W Ω : Set X} (hW : UniqueDiffOn ℝ W) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ n f W)
    (hpos : ∀ x ∈ Ω, 0 ≤ τ x → x ∈ W)
    (hneg : ∀ x ∈ Ω, τ x ≤ 0 → ∀ k, heightScale τ e (c k) x ∈ W) {x : X} (hx : x ∈ Ω)
    {k : ℕ} (hk : k ≤ n) :
    iteratedFDeriv ℝ k (reflectExt τ e a c f) x =
      reflectSeries τ e a c (ftaylorSeriesWithin ℝ f W) x k := by
  rw [← iteratedFDerivWithin_of_isOpen k hΩ hx]
  exact ((hasFTaylorSeriesUpToOn_reflectExt hm (hf.ftaylorSeriesWithin hW) hpos
    hneg).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hΩ.uniqueDiffOn hx).symm

/-- **`Cⁿ` convergence of the extensions.** If the derivatives within `W` of order at most `n`
of a family converge continuously within `W`, the extensions converge in `Cⁿ` at every point of
an open set `Ω` whose part `τ ≥ 0` lies in `W` and whose part `τ ≤ 0` is reflected into `W`. -/
theorem tendstoContDiffAt_reflectExt {n : ℕ} (hm : ReflectMoments a c n)
    {κ : Type*} {l : Filter κ} {f : κ → X → F} {f₀ : X → F} {W Ω : Set X}
    (hW : UniqueDiffOn ℝ W) (hΩ : IsOpen Ω) (hf : ∀ i, ContDiffOn ℝ n (f i) W)
    (hf₀ : ContDiffOn ℝ n f₀ W) (hpos : ∀ x ∈ Ω, 0 ≤ τ x → x ∈ W)
    (hneg : ∀ x ∈ Ω, τ x ≤ 0 → ∀ k, heightScale τ e (c k) x ∈ W)
    (hconv : ∀ x ∈ W, ∀ k ≤ n, Tendsto
      (fun q : κ × X ↦ iteratedFDerivWithin ℝ k (f q.1) W q.2) (l ×ˢ 𝓝[W] x)
      (𝓝 (iteratedFDerivWithin ℝ k f₀ W x)))
    {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    TendstoContDiffAt ℝ n (fun i ↦ reflectExt τ e a c (f i)) (reflectExt τ e a c f₀) l x₀ := by
  rw [tendstoContDiffAt_iff]
  intro k hk
  have hposEq : ∀ g : X → F, ContDiffOn ℝ n g W → ∀ x ∈ Ω, 0 ≤ τ x →
      iteratedFDeriv ℝ k (reflectExt τ e a c g) x = iteratedFDerivWithin ℝ k g W x := by
    intro g hg x hx h0
    rw [iteratedFDeriv_reflectExt hm hW hΩ hg hpos hneg hx hk]
    simp [reflectSeries, h0, ftaylorSeriesWithin]
  have hnegEq : ∀ g : X → F, ContDiffOn ℝ n g W → ∀ x ∈ Ω, τ x ≤ 0 →
      iteratedFDeriv ℝ k (reflectExt τ e a c g) x = ∑ j, a j •
        (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ heightScale τ e (c j)))
          (iteratedFDerivWithin ℝ k g W (heightScale τ e (c j) x)) := by
    intro g hg x hx h0
    rw [iteratedFDeriv_reflectExt hm hW hΩ hg hpos hneg hx hk,
      reflectSeries_eq_reflectSumSeries hm _ h0 hk]
    simp [reflectSumSeries, ftaylorSeriesWithin]
  have hsplit : 𝓝 x₀ = 𝓝[{x | 0 ≤ τ x}] x₀ ⊔ 𝓝[{x | τ x ≤ 0}] x₀ := by
    rw [← nhdsWithin_union]
    have : {x | 0 ≤ τ x} ∪ {x | τ x ≤ 0} = univ := by
      ext x
      simp [le_total]
    rw [this, nhdsWithin_univ]
  rw [hsplit, Filter.prod_sup]
  refine Tendsto.sup ?_ ?_
  · by_cases h0 : 0 ≤ τ x₀
    · have hx₀W := hpos x₀ hx₀ h0
      rw [hposEq f₀ hf₀ x₀ hx₀ h0]
      have hmem : {x | 0 ≤ τ x} ∩ Ω ∈ 𝓝[{x | 0 ≤ τ x}] x₀ :=
        inter_mem_nhdsWithin _ (hΩ.mem_nhds hx₀)
      have hWmem : W ∈ 𝓝[{x | 0 ≤ τ x}] x₀ :=
        mem_of_superset hmem fun x hx ↦ hpos x hx.2 hx.1
      refine ((hconv x₀ hx₀W k hk).mono_left
        (Filter.prod_mono le_rfl (nhdsWithin_le_of_mem hWmem))).congr' ?_
      filter_upwards [tendsto_snd.eventually hmem] with q hq
      exact (hposEq (f q.1) (hf q.1) q.2 hq.2 hq.1).symm
    · have hbot : 𝓝[{x | 0 ≤ τ x}] x₀ = ⊥ := by
        refine not_neBot.1 fun hne ↦ h0 ?_
        have hcl := mem_closure_iff_nhdsWithin_neBot.2 hne
        rwa [(isClosed_le continuous_const τ.continuous).closure_eq] at hcl
      rw [hbot, Filter.prod_bot]
      exact tendsto_bot
  · by_cases h0 : τ x₀ ≤ 0
    · rw [hnegEq f₀ hf₀ x₀ hx₀ h0]
      have hmem : {x | τ x ≤ 0} ∩ Ω ∈ 𝓝[{x | τ x ≤ 0}] x₀ :=
        inter_mem_nhdsWithin _ (hΩ.mem_nhds hx₀)
      have hT : ∀ j, Tendsto (fun q : κ × X ↦
          (ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin k ↦ heightScale τ e (c j)))
            (iteratedFDerivWithin ℝ k (f q.1) W (heightScale τ e (c j) q.2)))
          (l ×ˢ 𝓝[{x | τ x ≤ 0}] x₀)
          (𝓝 ((ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin k ↦ heightScale τ e (c j)))
            (iteratedFDerivWithin ℝ k f₀ W (heightScale τ e (c j) x₀)))) := by
        intro j
        have hRW : heightScale τ e (c j) x₀ ∈ W := hneg x₀ hx₀ h0 j
        have hmap : Tendsto (fun q : κ × X ↦ (q.1, heightScale τ e (c j) q.2))
            (l ×ˢ 𝓝[{x | τ x ≤ 0}] x₀) (l ×ˢ 𝓝[W] (heightScale τ e (c j) x₀)) := by
          refine tendsto_fst.prodMk ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨((heightScale τ e (c j)).continuous.tendsto x₀).comp
            (tendsto_snd.mono_right nhdsWithin_le_nhds), ?_⟩
          filter_upwards [tendsto_snd.eventually hmem] with q hq
          exact hneg q.2 hq.2 hq.1 j
        exact ((ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin k ↦ heightScale τ e (c j))).continuous.tendsto _).comp
          ((hconv _ hRW k hk).comp hmap)
      refine (tendsto_finsetSum Finset.univ fun j _ ↦ (hT j).const_smul (a j)).congr' ?_
      filter_upwards [tendsto_snd.eventually hmem] with q hq
      exact (hnegEq (f q.1) (hf q.1) q.2 hq.2 hq.1).symm
    · have hbot : 𝓝[{x | τ x ≤ 0}] x₀ = ⊥ := by
        refine not_neBot.1 fun hne ↦ h0 ?_
        have hcl := mem_closure_iff_nhdsWithin_neBot.2 hne
        rwa [(isClosed_le τ.continuous continuous_const).closure_eq] at hcl
      rw [hbot, Filter.prod_bot]
      exact tendsto_bot

end Reflection

/-- **Uniform convergence on a neighbourhood within `W` gives continuous convergence within
`W`** at a point where the limit is continuous within `W`. -/
theorem tendsto_prod_nhdsWithin_of_tendstoUniformlyOn {κ α Y : Type*} [TopologicalSpace α]
    [PseudoMetricSpace Y] {l : Filter κ} {G : κ → α → Y} {g : α → Y} {K W : Set α} {x : α}
    (hK : K ∈ 𝓝[W] x) (hG : TendstoUniformlyOn G g l K) (hg : ContinuousWithinAt g W x) :
    Tendsto (fun q : κ × α ↦ G q.1 q.2) (l ×ˢ 𝓝[W] x) (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := Metric.tendstoUniformlyOn_iff.1 hG (ε / 2) (half_pos hε)
  have h2 := Metric.tendsto_nhds.1 hg (ε / 2) (half_pos hε)
  filter_upwards [tendsto_fst.eventually h1, tendsto_snd.eventually h2,
    tendsto_snd.eventually hK] with q hq1 hq2 hq3
  calc dist (G q.1 q.2) (g x) ≤ dist (G q.1 q.2) (g q.2) + dist (g q.2) (g x) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact hq1 q.2 hq3) hq2
    _ = ε := add_halves ε

end JainFirst.Unconditional.Extraction.SmallEnergy
