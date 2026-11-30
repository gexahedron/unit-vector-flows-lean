module

public import JainFirst.Floer.V4.Coherence
public import JainFirst.Floer.PolygonCalculus
public import Mathlib.Data.Set.Defs
import all JainFirst.Floer.V4.Coherence
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
Three moving matches with common distinct limits fix the relative disc
automorphism in the limit. The determinant of the interpolation equations
tends to a nonzero Vandermonde product. Smooth dependence of the fractional
linear formula then gives uniform convergence of every jet on compact sets.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false

private def fractionalLinear (q : (ℂ × ℂ) × ℂ) : ℂ :=
  q.1.1 * ((q.2 - q.1.2) / (1 - (starRingEnd ℂ) q.1.2 * q.2))

private theorem exists_fractionalLinear (f : DiscAutomorphism) :
    ∃ c a : ℂ, ‖a‖ < 1 ∧
      EqOn f.toFun (fun z ↦ fractionalLinear ((c, a), z)) closedDisc := by
  obtain ⟨c, a, -, h⟩ := exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    f.holomorphic f.holomorphic_inv f.interior f.interior_inv
    (f.inverse.1.mono ball_subset_closedBall) (f.inverse.2.mono ball_subset_closedBall)
  have hOpen : EqOn f.toFun (fun z ↦ fractionalLinear (((c : ℂ), (a : ℂ)), z)) openDisc := by
    intro z hz
    let w := Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz)
    simpa only [w, Complex.UnitDisc.coe_mk, coe_unitDiscStandardAutomorphismEquiv_apply,
      fractionalLinear] using h w
  have hCont : ContinuousOn (fun z ↦ fractionalLinear (((c : ℂ), (a : ℂ)), z)) closedDisc := by
    have h : ContinuousOn (fun z ↦ (c : ℂ) * blaschkeFactor (a : ℂ) z) closedDisc :=
      continuousOn_const.mul (analyticOnNhd_blaschkeFactor (a : ℂ)).continuousOn
    refine h.congr ?_
    intro z _
    simp only [fractionalLinear, blaschkeFactor_of_norm_lt_one a.norm_lt_one]
  exact ⟨c, a, a.norm_lt_one, hOpen.of_subset_closure f.continuous hCont ball_subset_closedBall
    (closure_ball _ one_ne_zero).ge⟩

private theorem tendsto_fractionalLinear_coefficients
    (f : ℕ → DiscAutomorphism) (x y : ℕ → Fin 3 → ℂ) (p : Fin 3 → ℂ)
    (hp : Injective p) (hx : ∀ i, Tendsto (fun k ↦ x k i) atTop (𝓝 (p i)))
    (hy : ∀ i, Tendsto (fun k ↦ y k i) atTop (𝓝 (p i)))
    (hxdisc : ∀ k i, x k i ∈ closedDisc)
    (hmatch : ∀ k i, (f k).toFun (x k i) = y k i)
    (c a : ℕ → ℂ) (ha : ∀ k, ‖a k‖ < 1)
    (hform : ∀ k, EqOn (f k).toFun (fun z ↦ fractionalLinear ((c k, a k), z)) closedDisc) :
    Tendsto (fun k ↦ (c k, a k)) atTop (𝓝 ((1 : ℂ), (0 : ℂ))) := by
  let b (k : ℕ) := (starRingEnd ℂ) (a k)
  let dx (k : ℕ) (i : Fin 3) := x k i - x k 0
  let dy (k : ℕ) (i : Fin 3) := y k i - y k 0
  let dxy (k : ℕ) (i : Fin 3) := x k i * y k i - x k 0 * y k 0
  let dp (i : Fin 3) := p i - p 0
  let dp₂ (i : Fin 3) := p i * p i - p 0 * p 0
  let det (k : ℕ) := dx k 1 * dxy k 2 - dx k 2 * dxy k 1
  let detLim := dp 1 * dp₂ 2 - dp 2 * dp₂ 1
  have hx' (i : Fin 3) : Tendsto (fun k ↦ dx k i) atTop (𝓝 (dp i)) :=
    (hx i).sub (hx 0)
  have hy' (i : Fin 3) : Tendsto (fun k ↦ dy k i) atTop (𝓝 (dp i)) :=
    (hy i).sub (hy 0)
  have hxy' (i : Fin 3) : Tendsto (fun k ↦ dxy k i) atTop (𝓝 (dp₂ i)) :=
    ((hx i).mul (hy i)).sub ((hx 0).mul (hy 0))
  have hdet : Tendsto det atTop (𝓝 detLim) :=
    ((hx' 1).mul (hxy' 2)).sub ((hx' 2).mul (hxy' 1))
  have hdp (i j : Fin 3) (hij : i ≠ j) : p i - p j ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hij (hp h)
  have hdet_ne : detLim ≠ 0 := by
    have hfactor : detLim = (p 1 - p 0) * (p 2 - p 0) * (p 2 - p 1) := by
      dsimp only [detLim, dp, dp₂]
      ring
    rw [hfactor]
    exact mul_ne_zero (mul_ne_zero (hdp 1 0 (by decide)) (hdp 2 0 (by decide)))
      (hdp 2 1 (by decide))
  have hlinear (k : ℕ) (i : Fin 3) :
      c k * x k i - c k * a k + b k * (x k i * y k i) = y k i := by
    have hden : 1 - b k * x k i ≠ 0 :=
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.1 (hxdisc k i)) (ha k)
    have hdiv : c k * (x k i - a k) / (1 - b k * x k i) = y k i := by
      simpa only [fractionalLinear, mul_div_assoc, b] using
        (hform k (hxdisc k i)).symm.trans (hmatch k i)
    linear_combination (div_eq_iff hden).1 hdiv
  have hdiff (k : ℕ) (i : Fin 3) :
      c k * dx k i + b k * dxy k i = dy k i := by
    dsimp only [dx, dy, dxy]
    linear_combination hlinear k i - hlinear k 0
  have hbEq (k : ℕ) : b k * det k = dx k 1 * dy k 2 - dx k 2 * dy k 1 := by
    dsimp only [det]
    linear_combination dx k 1 * hdiff k 2 - dx k 2 * hdiff k 1
  have hb : Tendsto b atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ dx k 1 * dy k 2 - dx k 2 * dy k 1)
        atTop (𝓝 0) := by
      simpa only [mul_comm (dp 2) (dp 1), sub_self] using
        ((hx' 1).mul (hy' 2)).sub ((hx' 2).mul (hy' 1))
    have hq := hnum.div hdet hdet_ne
    change Tendsto (fun k ↦ (dx k 1 * dy k 2 - dx k 2 * dy k 1) / det k)
      atTop (𝓝 ((0 : ℂ) / detLim)) at hq
    rw [zero_div] at hq
    exact hq.congr' ((hdet.eventually_ne hdet_ne).mono fun k hk ↦
      (div_eq_iff hk).2 (hbEq k).symm)
  have hc : Tendsto c atTop (𝓝 1) := by
    have hne : dp 1 ≠ 0 := hdp 1 0 (by decide)
    have hnum : Tendsto (fun k ↦ dy k 1 - b k * dxy k 1) atTop (𝓝 (dp 1)) := by
      simpa only [zero_mul, sub_zero] using (hy' 1).sub (hb.mul (hxy' 1))
    have hq := hnum.div (hx' 1) hne
    change Tendsto (fun k ↦ (dy k 1 - b k * dxy k 1) / dx k 1)
      atTop (𝓝 (dp 1 / dp 1)) at hq
    rw [div_self hne] at hq
    refine hq.congr' (((hx' 1).eventually_ne hne).mono fun k hk ↦ (div_eq_iff hk).2 ?_)
    linear_combination -(hdiff k 1)
  have htA : Tendsto a atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.conjCLE_apply, b, map_zero, starRingEnd_apply,
      star_star] using
      (Complex.conjCLE.continuous.tendsto (0 : ℂ)).comp hb
  exact hc.prodMk_nhds htA

private theorem uniqueDiffOn_closedBall_of_pos {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : E) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ (closedBall p r) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ hr.ne']
    exact nonempty_ball.2 hr)

private theorem contDiffOn_fractionalLinear {S : Set ℂ} (hS : S ⊆ closedDisc) :
    ContDiffOn ℝ ∞ fractionalLinear
      (closedBall ((1 : ℂ), (0 : ℂ)) (1 / 2) ×ˢ S) := by
  intro q hq
  have hdist := Metric.mem_closedBall.1 hq.1
  rw [Prod.dist_eq, dist_zero_right] at hdist
  have haHalf : ‖q.1.2‖ ≤ (1 / 2 : ℝ) := (le_max_right _ _).trans hdist
  have ha : ‖q.1.2‖ < 1 := haHalf.trans_lt (by norm_num)
  have hden : 1 - (starRingEnd ℂ) q.1.2 * q.2 ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.1 (hS hq.2)) ha
  have hC : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.1) q :=
    (contDiff_fst.comp contDiff_fst).contDiffAt
  have hA : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ ↦ q.1.2) q :=
    (contDiff_snd.comp contDiff_fst).contDiffAt
  have hZ : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ ↦ q.2) q :=
    contDiff_snd.contDiffAt
  have hConj : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ ↦ (starRingEnd ℂ) q.1.2) q :=
    Complex.conjCLE.contDiff.contDiffAt.comp q hA
  have hDen := (contDiffAt_const (c := (1 : ℂ))).sub (hConj.mul hZ)
  simpa only [fractionalLinear, div_eq_mul_inv, Pi.mul_apply] using!
    (hC.mul ((hZ.sub hA).mul (hDen.inv hden))).contDiffWithinAt

/-- Three matches whose two triples converge to the same distinct points imply
uniform convergence of every within derivative to the identity. The set of
differentiation may meet the boundary of the closed disc. -/
theorem discAutomorphism_tendsto_jets_of_three_matches
    (f : ℕ → DiscAutomorphism) (x y : ℕ → Fin 3 → ℂ) (p : Fin 3 → ℂ)
    (hp : Injective p) (hx : ∀ i, Tendsto (fun k ↦ x k i) atTop (𝓝 (p i)))
    (hy : ∀ i, Tendsto (fun k ↦ y k i) atTop (𝓝 (p i)))
    (hxdisc : ∀ k i, x k i ∈ closedDisc)
    (hmatch : ∀ k i, (f k).toFun (x k i) = y k i)
    {S K : Set ℂ} (hS : S ⊆ closedDisc) (huniq : UniqueDiffOn ℝ S)
    (hK : IsCompact K) (hKS : K ⊆ S) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (f k).toFun S)
      (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) S) atTop K := by
  choose c a ha hform using fun k ↦ exists_fractionalLinear (f k)
  have hcoeff := tendsto_fractionalLinear_coefficients f x y p hp hx hy hxdisc hmatch c a ha hform
  let p₀ : ℂ × ℂ := (1, 0)
  let P := closedBall p₀ (1 / 2)
  let jet (q : (ℂ × ℂ) × ℂ) :=
    iteratedFDerivWithin ℝ r (fun z ↦ fractionalLinear (q.1, z)) S q.2
  have hP : UniqueDiffOn ℝ P := uniqueDiffOn_closedBall_of_pos p₀ (by norm_num)
  have hjets : ContinuousOn jet (P ×ˢ S) :=
    (contDiffOn_fractionalLinear hS).continuousOn_iteratedFDerivWithin_prod_right
      (hP.prod huniq) r (by simp)
  have hcpt : IsCompact (P ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have hUC := hcpt.uniformContinuousOn_of_continuous
    (hjets.mono (prod_mono Subset.rfl hKS))
  have h_in : ∀ᶠ k in atTop, ∀ z ∈ K, ((c k, a k), z) ∈ P ×ˢ K := by
    filter_upwards [hcoeff.eventually (ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1 / 2))]
      with k hk z hz
    exact ⟨ball_subset_closedBall hk, hz⟩
  have h₀ : ∀ z ∈ K, (p₀, z) ∈ P ×ˢ K := fun z hz ↦
    ⟨mem_closedBall_self (by norm_num), hz⟩
  have hinput : TendstoUniformlyOn (fun k z ↦ ((c k, a k), z)) (fun z ↦ (p₀, z)) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hcoeff ε hε] with k hk z _
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hk
  have h := UniformContinuousOn.comp_tendstoUniformlyOn_eventually h_in h₀ hUC hinput
  have hleft (k : ℕ) : EqOn (fun z ↦ jet ((c k, a k), z))
      (iteratedFDerivWithin ℝ r (f k).toFun S) K :=
    fun _ hz ↦ iteratedFDerivWithin_congr ((hform k).symm.mono hS) (hKS hz) r
  refine (h.congr (Eventually.of_forall hleft)).congr_right ?_
  intro z _
  simp only [jet, p₀, fractionalLinear, map_zero, zero_mul, sub_zero, div_one, one_mul]
  rfl

/-- The strictly ordered angles in a single turn give distinct punctures. -/
theorem polygonDomain_puncture_injective {n : ℕ} (d : PolygonDomain n) :
    Injective d.puncture := by
  intro i j h
  apply d.ordered.injective
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨d.angle_nonneg i, d.angle_lt i⟩ ⟨d.angle_nonneg j, d.angle_lt j⟩
    (Subtype.ext h)

/-- Two actual rescalings of the same stable component differ by coordinate
changes converging smoothly to the identity on every compact subset. -/
theorem relativeComponentRescalings_tendsto_id
    {O : Type} {n m : ℕ} (hm : 1 ≤ m)
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ ψ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hφ : V4.ComponentLimit X Y ds d φ π)
    (hψ : V4.ComponentLimit X Y ds d ψ π)
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ d.surface) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (ψ k).toFun) d.surface)
      (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K := by
  let idx (i : Fin 3) : Fin (m + 2) := ⟨i.val, i.isLt.trans_le (by omega)⟩
  have hidx : Injective idx := fun _ _ h ↦
    Fin.ext (congrArg (fun i : Fin (m + 2) ↦ i.val) h)
  choose j hj using fun i : Fin 3 ↦ hφ.1 (idx i)
  let f (k : ℕ) := (ψ k).trans (φ k).symm
  let x (k : ℕ) (i : Fin 3) := (ψ k).invFun ((ds k).puncture (j i))
  let y (k : ℕ) (i : Fin 3) := (φ k).invFun ((ds k).puncture (j i))
  let p (i : Fin 3) := d.puncture (idx i)
  have hpc (k : ℕ) (i : Fin 3) : (ds k).puncture (j i) ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary (j i))
  have hmatch (k : ℕ) (i : Fin 3) : (f k).toFun (x k i) = y k i := by
    change (φ k).invFun ((ψ k).toFun ((ψ k).invFun ((ds k).puncture (j i)))) = _
    rw [(ψ k).inverse.2 (hpc k i)]
  have hx (i : Fin 3) : Tendsto (fun k ↦ x k i) atTop (𝓝 (p i)) := by
    simpa only [x, p, hj i] using hψ.2.2.1 (j i)
  have hy (i : Fin 3) : Tendsto (fun k ↦ y k i) atTop (𝓝 (p i)) := by
    simpa only [y, p, hj i] using hφ.2.2.1 (j i)
  exact discAutomorphism_tendsto_jets_of_three_matches (S := d.surface) f x y p
    ((polygonDomain_puncture_injective d).comp hidx) hx hy
    (fun k i ↦ (ψ k).mapsTo_closed_inv (hpc k i)) hmatch
    (fun _ hz ↦ hz.1) d.uniqueDiffOn_surface hK hKS r


end JainFirst.Floer.V4
