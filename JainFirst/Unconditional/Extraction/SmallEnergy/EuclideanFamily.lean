module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.WithLp
public import TauCeti.Geometry.Symplectic.Floer.Graph
import TauCeti.MeasureTheory.Integral.WithLp
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Small energy, interior: the Euclidean mean-value inequality along convergent families

McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (i) with Lemma 4.3.3: for a `C²`
almost complex structure the energy density of a holomorphic curve satisfies
`Δ ‖∂ₛu‖² ≥ -A ‖∂ₛu‖⁴`, hence `π r² ‖∂ₛu(z₀)‖² ≤ 8 ∫_{B_r(z₀)} ‖∂ₛu‖²` once the energy is below a
threshold. By Remark 4.3.2 the threshold depends only on `C²` bounds of the structure. Here the
structures form a convergent sequence `J n → J ∞` in `C²` (the index is `OnePoint ℕ`), and one
threshold works for every member (`exists_uniform_meanValue_of_tendstoContDiffAt`).

For the inhomogeneous equation `∂ₜu - X(z, u) i = J(z, u)(∂ₛu - X(z, u) 1)` with a
domain-dependent structure and Hamiltonian one-form, Gromov's graph construction (McDuff–Salamon
§8.1, `TauCeti.Floer.graphStructure`) gives the estimate
`π r² ‖∂ₛu(z₀)‖² ≤ 7 π r² + 8 ∫_{B_r(z₀)} ‖∂ₛu‖²` below a threshold for the graph energy
`π r² + ∫ ‖∂ₛu‖²` (TauCeti `Floer.exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_of_small_energy`
for one datum). The uniform version along convergent data is
`exists_uniform_floer_meanValue_of_tendstoContDiffAt`: the graph structures of convergent data
converge in `C²` (`tendstoContDiffAt_graphStructure`).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

/-! ### Joint continuity of the derivatives of a convergent family -/

section Family

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of order at most `n` of a sequence converging in `C^n`, together with its
limit, are jointly continuous on `OnePoint ℕ × K`. -/
theorem continuousOn_onePoint_iteratedFDeriv {f : OnePoint ℕ → E → F} {K : Set E} {n k : ℕ}
    (hk : k ≤ n) (hf : ∀ p, ∀ x ∈ K, ContDiffAt ℝ n (f p) x)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ n (fun m : ℕ ↦ f m) (f ∞) atTop x) :
    ContinuousOn (fun q : OnePoint ℕ × E ↦ iteratedFDeriv ℝ k (f q.1) q.2) (univ ×ˢ K) := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  rintro ⟨p, x⟩ ⟨-, hx⟩
  apply ContinuousAt.continuousWithinAt
  induction p using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_infty_eq, sup_prod, tendsto_sup,
      coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    constructor
    · rw [← map_id (f := 𝓝 x), prod_map_map_eq, tendsto_map'_iff]
      exact (hconv x hx).tendsto_iteratedFDeriv hk
    · rw [pure_prod, tendsto_map'_iff]
      exact ((hf ∞ x hx).continuousAt_iteratedFDeriv hk').tendsto
  | coe m =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, nhds_discrete, Filter.map_pure,
      pure_prod, tendsto_map'_iff]
    exact ((hf m x hx).continuousAt_iteratedFDeriv hk').tendsto

/-- One nonnegative bound for the derivatives of order at most `n` of all members of a
convergent family on a compact set. -/
theorem exists_bound_iteratedFDeriv_onePoint {f : OnePoint ℕ → E → F} {K : Set E} {n : ℕ}
    (hK : IsCompact K) (hf : ∀ p, ∀ x ∈ K, ContDiffAt ℝ n (f p) x)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ n (fun m : ℕ ↦ f m) (f ∞) atTop x) :
    ∃ C ≥ 0, ∀ p, ∀ x ∈ K, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (f p) x‖ ≤ C := by
  have hcomp : IsCompact (univ ×ˢ K : Set (OnePoint ℕ × E)) := isCompact_univ.prod hK
  have hb (k : ℕ) (hk : k ≤ n) : ∃ C, ∀ q ∈ (univ ×ˢ K : Set (OnePoint ℕ × E)),
      ‖iteratedFDeriv ℝ k (f q.1) q.2‖ ≤ C :=
    hcomp.exists_bound_of_continuousOn (continuousOn_onePoint_iteratedFDeriv hk hf hconv)
  choose! C hC using hb
  refine ⟨∑ k ∈ Finset.range (n + 1), |C k|, by positivity, fun p x hx k hk ↦ ?_⟩
  refine (hC k hk (p, x) ⟨mem_univ _, hx⟩).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

end Family

/-! ### The holomorphic mean-value inequality along a convergent family -/

section Holomorphic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Uniform small-energy estimate (McDuff–Salamon Lemma 4.3.1 (i), Remark 4.3.2).** Let
`J n → J ∞` be `C²` structures on a common open set `W` containing a compact set `K`, converging
in `C²` at every point of `K`, with `J p (x)² = -1` on `K`. One threshold `δ > 0` works for all
members: every solution `u` of `∂ₜu = J p (u) ∂ₛu` on `ball z₀ r`, `C³` there, with `∂ₛu`
continuous up to the boundary, image in `K` and energy `∫ ‖∂ₛu‖² < δ`, satisfies
`π r² ‖∂ₛu(z₀)‖² ≤ 8 ∫_{B_r(z₀)} ‖∂ₛu‖²`. -/
theorem exists_uniform_meanValue_of_tendstoContDiffAt
    {J : OnePoint ℕ → V → V →L[ℝ] V} {W K : Set V} (hW : IsOpen W)
    (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ J m) (J ∞) atTop x)
    (hJsq : ∀ p, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃r : ℝ⦄, 0 ≤ r →
      ContDiffOn ℝ 3 u (ball z₀ r) →
      ContinuousOn (fun y ↦ fderiv ℝ u y 1) (closedBall z₀ r) →
      (∀ y ∈ ball z₀ r, fderiv ℝ u y I = J p (u y) (fderiv ℝ u y 1)) →
      (∀ y ∈ ball z₀ r, u y ∈ K) →
      ∫ y in ball z₀ r, ‖fderiv ℝ u y 1‖ ^ 2 < δ →
      π * r ^ 2 * ‖fderiv ℝ u z₀ 1‖ ^ 2 ≤ 8 * ∫ y in ball z₀ r, ‖fderiv ℝ u y 1‖ ^ 2 := by
  have hcd (p : OnePoint ℕ) (x : V) (hx : x ∈ K) : ContDiffAt ℝ 2 (J p) x :=
    (hJ p).contDiffAt (hW.mem_nhds (hKW hx))
  obtain ⟨C, hC0, hC⟩ := exists_bound_iteratedFDeriv_onePoint hK hcd hconv
  set A := 4 * C * C + 2 * C ^ 2 + 8 * C ^ 2 * C ^ 2
  refine ⟨π / (8 * (A + 1)), by positivity, fun p u z₀ r hr hu hu' hCR huK hE ↦ ?_⟩
  have hI : 0 ≤ ∫ y in ball z₀ r, ‖fderiv ℝ u y 1‖ ^ 2 := by positivity
  refine pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball hr hu hu' hCR
    (fun y hy ↦ hcd p _ (huK y hy))
    (fun y hy ↦ hJsq p _ (huK y hy))
    (fun y hy ↦ by simpa using hC p _ (huK y hy) 0 (by norm_num))
    (fun y hy ↦ by simpa [norm_iteratedFDeriv_one] using hC p _ (huK y hy) 1 (by norm_num))
    (fun y hy ↦ hC p _ (huK y hy) 2 le_rfl) ?_
  rw [lt_div_iff₀ (by positivity)] at hE
  nlinarith

end Holomorphic

/-! ### Gromov's graph structure of convergent data -/

section Graph

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The algebraic part of Gromov's structure: the endomorphism of `WithLp 2 (ℂ × V)` built from
a structure `A` on `V` and a one-form `B : ℂ →L[ℝ] V`. -/
def graphOperator (q : (V →L[ℝ] V) × (ℂ →L[ℝ] V)) :
    WithLp 2 (ℂ × V) →L[ℝ] WithLp 2 (ℂ × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.toContinuousLinearMap ∘L
    (inl ℝ ℂ V ∘L ContinuousLinearMap.mul ℝ ℂ I ∘L fst ℝ ℂ V +
      inr ℝ ℂ V ∘L (q.1 ∘L (snd ℝ ℂ V - q.2 ∘L fst ℝ ℂ V) +
        q.2 ∘L ContinuousLinearMap.mul ℝ ℂ I ∘L fst ℝ ℂ V)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toContinuousLinearMap

theorem contDiff_graphOperator : ContDiff ℝ ⊤ (graphOperator (V := V)) := by
  unfold graphOperator
  exact contDiff_const.clm_comp ((contDiff_const.add (contDiff_const.clm_comp
    ((contDiff_fst.clm_comp (contDiff_const.sub (contDiff_snd.clm_comp contDiff_const))).add
      (contDiff_snd.clm_comp contDiff_const)))).clm_comp contDiff_const)

theorem graphStructure_eq_graphOperator (J : ℂ × V → V →L[ℝ] V) (X : ℂ × V → ℂ →L[ℝ] V) :
    TauCeti.Floer.graphStructure J X = fun p ↦ graphOperator (J p.ofLp, X p.ofLp) := by
  funext p
  ext1 ζ
  rw [TauCeti.Floer.graphStructure_apply]
  simp [graphOperator, WithLp.ext_iff]

/-- The graph structures of data converging in `C²` converge in `C²`. -/
theorem tendstoContDiffAt_graphStructure {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V}
    {X : OnePoint ℕ → ℂ × V → ℂ →L[ℝ] V} {W : Set (ℂ × V)} (hW : IsOpen W)
    (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hX : ∀ p, ContDiffOn ℝ 2 (X p) W)
    {q : WithLp 2 (ℂ × V)} (hq : q.ofLp ∈ W)
    (hJc : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ J m) (J ∞) atTop q.ofLp)
    (hXc : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ X m) (X ∞) atTop q.ofLp) :
    TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ TauCeti.Floer.graphStructure (J m) (X m))
      (TauCeti.Floer.graphStructure (J ∞) (X ∞)) atTop q := by
  have hWq : ∀ᶠ y in 𝓝 q, y.ofLp ∈ W :=
    (WithLp.prod_continuous_ofLp 2 ℂ V).continuousAt.preimage_mem_nhds (hW.mem_nhds hq)
  have hofl : ContDiff ℝ ⊤ (WithLp.ofLp : WithLp 2 (ℂ × V) → ℂ × V) := WithLp.contDiff_ofLp
  have hofl2 (y : WithLp 2 (ℂ × V)) :
      ContDiffAt ℝ 2 (WithLp.ofLp : WithLp 2 (ℂ × V) → ℂ × V) y :=
    (hofl.of_le le_top).contDiffAt
  have hevJ : ∀ᶠ y : ℕ × WithLp 2 (ℂ × V) in atTop ×ˢ 𝓝 q,
      ContDiffAt ℝ 2 (fun w : WithLp 2 (ℂ × V) ↦ J y.1 w.ofLp) y.2 := by
    filter_upwards [hWq.prod_inr atTop] with y hy
    exact ((hJ y.1).contDiffAt (hW.mem_nhds hy)).comp y.2 (hofl2 y.2)
  have hevX : ∀ᶠ y : ℕ × WithLp 2 (ℂ × V) in atTop ×ˢ 𝓝 q,
      ContDiffAt ℝ 2 (fun w : WithLp 2 (ℂ × V) ↦ X y.1 w.ofLp) y.2 := by
    filter_upwards [hWq.prod_inr atTop] with y hy
    exact ((hX y.1).contDiffAt (hW.mem_nhds hy)).comp y.2 (hofl2 y.2)
  have hJinf : ContDiffAt ℝ 2 (fun w : WithLp 2 (ℂ × V) ↦ J ∞ w.ofLp) q :=
    ((hJ ∞).contDiffAt (hW.mem_nhds hq)).comp q (hofl2 q)
  have hXinf : ContDiffAt ℝ 2 (fun w : WithLp 2 (ℂ × V) ↦ X ∞ w.ofLp) q :=
    ((hX ∞).contDiffAt (hW.mem_nhds hq)).comp q (hofl2 q)
  have hJ' : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ fun w : WithLp 2 (ℂ × V) ↦ J m w.ofLp)
      (fun w ↦ J ∞ w.ofLp) atTop q := by
    refine (hJc.comp (f := fun _ : ℕ ↦ (WithLp.ofLp : WithLp 2 (ℂ × V) → ℂ × V))
      (hofl2 q).tendstoContDiffAt_const ?_ (Eventually.of_forall fun y ↦ hofl2 y.2)
      ((hJ ∞).contDiffAt (hW.mem_nhds hq)) (hofl2 q))
    filter_upwards [hWq.prod_inr atTop] with y hy
    exact (hJ y.1).contDiffAt (hW.mem_nhds hy)
  have hX' : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ fun w : WithLp 2 (ℂ × V) ↦ X m w.ofLp)
      (fun w ↦ X ∞ w.ofLp) atTop q := by
    refine (hXc.comp (f := fun _ : ℕ ↦ (WithLp.ofLp : WithLp 2 (ℂ × V) → ℂ × V))
      (hofl2 q).tendstoContDiffAt_const ?_ (Eventually.of_forall fun y ↦ hofl2 y.2)
      ((hX ∞).contDiffAt (hW.mem_nhds hq)) (hofl2 q))
    filter_upwards [hWq.prod_inr atTop] with y hy
    exact (hX y.1).contDiffAt (hW.mem_nhds hy)
  have hpair := hJ'.prodMk hX' hevJ hevX hJinf hXinf
  have hG (a : (V →L[ℝ] V) × (ℂ →L[ℝ] V)) : ContDiffAt ℝ 2 (graphOperator (V := V)) a :=
    ((contDiff_graphOperator (V := V)).of_le le_top).contDiffAt
  have hcomp : TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ graphOperator (V := V) ∘ fun w : WithLp 2 (ℂ × V) ↦ (J m w.ofLp, X m w.ofLp))
      (graphOperator (V := V) ∘ fun w : WithLp 2 (ℂ × V) ↦ (J ∞ w.ofLp, X ∞ w.ofLp)) atTop q :=
    TendstoContDiffAt.comp (hG _).tendstoContDiffAt_const hpair
      (Eventually.of_forall fun _ ↦ hG _)
      (hevJ.and hevX |>.mono fun y hy ↦ hy.1.prodMk hy.2) (hG _) (hJinf.prodMk hXinf)
  simp only [graphStructure_eq_graphOperator]
  exact hcomp
end Graph

/-! ### The inhomogeneous equation along convergent data -/

section Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Uniform small-energy estimate for the inhomogeneous equation** (McDuff–Salamon
Lemma 4.3.1 (i) and §8.1, Remark 4.3.2). Let `J n → J ∞` and `X n → X ∞` be `C²` on a common open
set `W ⊆ ℂ × V` containing `D × K` (`D`, `K` compact), converging in `C²` at every point of
`D × K`, with `J p (z, x)² = -1` there. One threshold `δ > 0` works for all members: a solution
`u` of `∂ₜu - X p (z, u) i = J p (z, u)(∂ₛu - X p (z, u) 1)` on `ball z₀ r ⊆ D` (`C³` on the
disc, `∂ₛu` continuous up to the boundary, image in `K`) with graph energy
`π r² + ∫_{B_r(z₀)} ‖∂ₛu‖² < δ` satisfies
`π r² ‖∂ₛu(z₀)‖² ≤ 7 π r² + 8 ∫_{B_r(z₀)} ‖∂ₛu‖²`. -/
theorem exists_uniform_floer_meanValue_of_tendstoContDiffAt
    {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V} {X : OnePoint ℕ → ℂ × V → ℂ →L[ℝ] V}
    {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hX : ∀ p, ContDiffOn ℝ 2 (X p) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ J m) (J ∞) atTop q)
    (hXc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ X m) (X ∞) atTop q)
    (hJsq : ∀ p, ∀ z ∈ D, ∀ x ∈ K, ∀ v, J p (z, x) (J p (z, x) v) = -v) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃r : ℝ⦄, 0 ≤ r → ball z₀ r ⊆ D →
      ContDiffOn ℝ 3 u (ball z₀ r) → ContinuousOn (fun y ↦ fderiv ℝ u y 1) (closedBall z₀ r) →
      (∀ y ∈ ball z₀ r, fderiv ℝ u y I - X p (y, u y) I =
        J p (y, u y) (fderiv ℝ u y 1 - X p (y, u y) 1)) →
      (∀ y ∈ ball z₀ r, u y ∈ K) →
      π * r ^ 2 + ∫ y in ball z₀ r, ‖fderiv ℝ u y 1‖ ^ 2 < δ →
      π * r ^ 2 * ‖fderiv ℝ u z₀ 1‖ ^ 2 ≤
        7 * π * r ^ 2 + 8 * ∫ y in ball z₀ r, ‖fderiv ℝ u y 1‖ ^ 2 := by
  let G (p : OnePoint ℕ) := TauCeti.Floer.graphStructure (J p) (X p)
  let W' : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' W
  let K' : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' (D ×ˢ K)
  have hK' : IsCompact K' :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toHomeomorph.isCompact_preimage.2 (hD.prod hK)
  obtain ⟨δ, hδ, hmean⟩ := exists_uniform_meanValue_of_tendstoContDiffAt (J := G) (W := W')
    (hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V))
    (fun p ↦ TauCeti.Floer.contDiffOn_graphStructure (hJ p) (hX p)) hK' (preimage_mono hDKW)
    (fun q hq ↦ tendstoContDiffAt_graphStructure hW hJ hX (hDKW hq) (hJc _ hq) (hXc _ hq))
    (fun p q hq ζ ↦ TauCeti.Floer.graphStructure_graphStructure (hJsq p _ hq.1 _ hq.2) ζ)
  refine ⟨δ, hδ, fun p u z₀ r hr hrD hu hu' hCR huK hE ↦ ?_⟩
  have hdiff : ∀ y ∈ ball z₀ r, DifferentiableAt ℝ u y := fun y hy ↦
    (hu.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hy)
  have hint : IntegrableOn (fun y ↦ ‖fderiv ℝ u y 1‖ ^ 2) (ball z₀ r) :=
    (hu'.norm.pow 2).integrableOn_compact (isCompact_closedBall z₀ r)
      |>.mono_set ball_subset_closedBall
  have hsmall : ∀ ρ, 0 ≤ ρ → ρ < r → π * ρ ^ 2 * ‖fderiv ℝ u z₀ 1‖ ^ 2 ≤
      7 * π * r ^ 2 + 8 * ∫ y in ball z₀ r, ‖fderiv ℝ u y 1‖ ^ 2 := by
    intro ρ hρ hρr
    have hsub : closedBall z₀ ρ ⊆ ball z₀ r := closedBall_subset_ball hρr
    have hsub' : ball z₀ ρ ⊆ ball z₀ r := ball_subset_closedBall.trans hsub
    have hgE := setIntegral_norm_fderiv_toLp_prodMk_apply_sq (μ := volume) measurableSet_ball
      (fun _ _ ↦ differentiableAt_fun_id) (fun y hy ↦ hdiff y (hsub' hy)) 1
      (by simpa using integrableOn_const (μ := volume) (s := ball z₀ ρ) (C := (1 : ℝ)))
      (hint.mono_set hsub')
    simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq, norm_one, one_pow,
      setIntegral_const, smul_eq_mul, mul_one, Complex.volume_real_ball z₀ hρ] at hgE
    have hmono : ∫ y in ball z₀ ρ, ‖fderiv ℝ u y 1‖ ^ 2 ≤
        ∫ y in ball z₀ r, ‖fderiv ℝ u y 1‖ ^ 2 :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball
        fun _ _ ↦ sq_nonneg _) (ball_subset_ball hρr.le).eventuallySubset
    have hπ : π * ρ ^ 2 ≤ π * r ^ 2 := by gcongr
    have h := hmean (p := p) (u := fun w ↦ WithLp.toLp 2 (w, u w)) hρ
      (WithLp.contDiff_toLp.comp_contDiffOn (contDiffOn_id.prodMk (hu.mono
        (ball_subset_closedBall.trans hsub))))
      (((WithLp.prod_continuous_toLp 2 ℂ V).comp_continuousOn
        ((continuousOn_const (c := (1 : ℂ))).prodMk
          (hu'.mono (hsub.trans ball_subset_closedBall)))).congr fun y hy ↦ by
          simp [fderiv_toLp_prodMk_apply differentiableAt_fun_id (hdiff y (hsub hy))])
      (fun y hy ↦ (TauCeti.Floer.fderiv_toLp_prodMk_I_eq_graphStructure_iff (hdiff y (hsub' hy))).2
        (hCR y (hsub' hy)))
      (fun y hy ↦ ⟨hrD (hsub' hy), huK y (hsub' hy)⟩)
      (by rw [hgE]; linarith)
    rw [hgE, norm_fderiv_toLp_prodMk_apply_sq differentiableAt_fun_id
      (hdiff z₀ (mem_ball_self (hρ.trans_lt hρr))) 1] at h
    simp only [fderiv_fun_id, ContinuousLinearMap.coe_id', id_eq, norm_one, one_pow] at h
    linarith
  rcases hr.eq_or_lt with rfl | hr
  · simp
  refine le_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ ↦
    π * ρ ^ 2 * ‖fderiv ℝ u z₀ 1‖ ^ 2).tendsto r).mono_left (nhdsWithin_le_nhds (s := Iio r))) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρr using hsmall ρ hρr.1.le hρr.2

end Floer

end JainFirst.Unconditional.Extraction.SmallEnergy
