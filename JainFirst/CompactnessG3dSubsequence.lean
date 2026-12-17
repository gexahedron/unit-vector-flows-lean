module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Integral.EnergyConcentration
public import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Hofer
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Concentration and subsequences on a closed source

The same subsequence works on all compact subsets of the complement of the concentration set.
We apply Arzelà–Ascoli on the closed source with its relative topology, so derivatives and their
limits are defined up to the edge of the source.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst

private theorem exists_relative_subsequence {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [SecondCountableTopology X] [PseudoMetricSpace Y]
    {S : Set X} (hS : IsClosed S) (Z : Finset X)
    {f : ℕ → X → Y} (h : EquicontinuousOn f (S \ ↑Z))
    (hK : ∀ x ∈ S \ (Z : Set X), ∃ K, IsCompact K ∧ ∀ n, f n x ∈ K) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ ContinuousOn g (S \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (S \ ↑Z) := by
  classical
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  let U : Set S := Subtype.val ⁻¹' (↑Z : Set X)ᶜ
  have hU : IsOpen U := Z.finite_toSet.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hm : MapsTo (Subtype.val : S → X) U (S \ ↑Z) := fun x hx ↦ ⟨x.2, hx⟩
  have he : EquicontinuousOn (fun n (x : S) ↦ f n x) U := by
    intro x hx
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
    intro ε hε
    exact (continuous_subtype_val.continuousWithinAt.tendsto_nhdsWithin hm).eventually
      (Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1 (h x (hm hx)) ε hε)
  obtain ⟨φ, hφ, v, hv⟩ :=
    he.exists_strictMono_tendstoLocallyUniformlyOn hU (fun x hx ↦ hK x (hm hx))
  let g : X → Y := fun x ↦ if hx : x ∈ S then v ⟨x, hx⟩ else f 0 x
  have hconv : TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) g atTop (S \ ↑Z) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    let a : ↥(S \ (Z : Set X)) → S := fun x ↦ ⟨x, x.2.1⟩
    have ha : Continuous a := continuous_subtype_val.subtype_mk _
    have hmaps : MapsTo a univ U := fun x _ ↦ x.2.2
    have hc := hv.comp a hmaps ha.continuousOn
    rw [tendstoLocallyUniformlyOn_univ] at hc
    have hg : (fun x : ↥(S \ (Z : Set X)) ↦ g x) = v ∘ a :=
      funext fun x ↦ dite_eq_left x.2.1
    change TendstoLocallyUniformly _ (fun x : ↥(S \ (Z : Set X)) ↦ g x) _
    rw [hg]
    exact hc
  exact ⟨φ, g, hφ,
    hconv.continuousOn (Eventually.of_forall fun n ↦ h.continuousOn (φ n)).frequently, hconv⟩

private theorem equicontinuousOn_of_within_derivatives {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℂ} (hS : IsClosed S)
    (hconv : Convex ℝ S) {Z : Finset ℂ} {f : ℕ → ℂ → F}
    (hf : ∀ n, DifferentiableOn ℝ (f n) S)
    (hbd : ∀ K, IsCompact K → K ⊆ S \ ↑Z → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (f n) S z‖ ≤ B) :
    EquicontinuousOn f (S \ ↑Z) := by
  intro x hx
  obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 Z.finite_toSet.isClosed.isOpen_compl x hx.2
  let K := S ∩ closedBall x (r / 2)
  have hK : IsCompact K := (isCompact_closedBall x (r / 2)).of_isClosed_subset
    (hS.inter isClosed_closedBall) inter_subset_right
  have hKS : K ⊆ S \ ↑Z := fun z hz ↦
    ⟨hz.1, hrZ (closedBall_subset_ball (by linarith : r / 2 < r) hz.2)⟩
  obtain ⟨B, hB⟩ := hbd K hK hKS
  have hxK : x ∈ K := ⟨hx.1, mem_closedBall_self (half_pos hr).le⟩
  refine Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.2 fun ε hε ↦ ?_
  have hnear : ∀ᶠ y in 𝓝[S \ (Z : Set ℂ)] x, y ∈ K :=
    mem_of_superset (inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr)))) fun y hy ↦ ⟨hy.1.1, hy.2⟩
  have hc : Continuous (fun y : ℂ ↦ max B 0 * dist y x) :=
    continuous_const.mul (continuous_id.dist continuous_const)
  have hlim : Tendsto (fun y : ℂ ↦ max B 0 * dist y x) (𝓝[S \ (Z : Set ℂ)] x) (𝓝 0) := by
    simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
  filter_upwards [hnear, hlim.eventually (gt_mem_nhds hε)] with y hy hyε n
  have hcK := hconv.inter (convex_closedBall x (r / 2))
  have hd := hcK.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f n) (f' := fderivWithin ℝ (f n) S) (C := max B 0)
      (fun z (hz : z ∈ K) ↦ ((hf n z hz.1).hasFDerivWithinAt).mono inter_subset_left)
      (fun z (hz : z ∈ K) ↦ (hB n z hz).trans (le_max_left _ _)) hxK hy
  rw [dist_comm (f n x) (f n y)]
  exact (by simpa only [dist_eq_norm] using hd : dist (f n y) (f n x) ≤
    max B 0 * dist y x).trans_lt hyε

/-- Given a blow-up criterion in terms of a nonnegative density, a sequence of maps into a
compact set has a locally uniform subsequential limit off a finite concentration set. The
derivatives within the closed convex source remain bounded on all compact subsets off that set.
The same density measures the total energy and the cost of every concentration point. -/
theorem exists_locallyUniformlyOn_subseq_off_finset_of_concentration
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {K : Set F} (hK : IsCompact K) {u : ℕ → ℂ → F}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) S) (huK : ∀ n, MapsTo (u n) S K)
    {e : ℕ → ℂ → ℝ} {δ E : ℝ} (hδ : 0 < δ)
    (he : ∀ n, ∀ z ∈ S, 0 ≤ e n z) (hint : ∀ n, IntegrableOn (e n) S)
    (hE : ∀ n, ∫ z in S, e n z ≤ E)
    (hconc : ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃z : ℕ → ℂ⦄ ⦃x : ℂ⦄,
      (∀ n, z n ∈ S) → x ∈ S → Tendsto z atTop (𝓝 x) →
      Tendsto (fun n ↦ ‖fderivWithin ℝ (u (φ n)) S (z n)‖) atTop atTop →
      ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball x r ∩ S, e (φ n) y) :
    ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → F), StrictMono φ ∧ ↑Z ⊆ S ∧ Z.card * δ ≤ E ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z r ∩ S, e (φ n) y) ∧
      ContinuousOn v (S \ ↑Z) ∧ MapsTo v (S \ ↑Z) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop (S \ ↑Z) ∧
      ∀ C, IsCompact C → C ⊆ S \ ↑Z →
        ∃ B, ∀ n, ∀ z ∈ C, ‖fderivWithin ℝ (u (φ n)) S z‖ ≤ B := by
  obtain ⟨φ, hφ, Z, hZ, hcard, hcost, hbd⟩ :=
    exists_strictMono_finset_forall_le_of_concentration hS.measurableSet hδ
      (fun n ↦ ((hu n).continuousOn_fderivWithin huniq le_rfl).norm) he hint hE hconc
  have hequi := equicontinuousOn_of_within_derivatives hS hconv
    (fun n ↦ (hu (φ n)).differentiableOn_one) hbd
  obtain ⟨ψ, v, hψ, hv, hlim⟩ := exists_relative_subsequence hS Z hequi
    (fun x hx ↦ ⟨K, hK, fun n ↦ huK (φ n) hx.1⟩)
  refine ⟨φ ∘ ψ, Z, v, hφ.comp hψ, hZ, hcard, fun z hz r hr ↦ ?_, hv, ?_, hlim, ?_⟩
  · exact hψ.tendsto_atTop.eventually (hcost z hz r hr)
  · exact fun x hx ↦ hK.isClosed.mem_of_tendsto (hlim.tendsto_at hx)
      (Eventually.of_forall fun n ↦ huK (φ (ψ n)) hx.1)
  · exact fun C hc hcZ ↦ (hbd C hc hcZ).imp fun B hB n ↦ hB (ψ n)

/-- A small-area derivative estimate for curves whose images stay in a fixed-sized neighbourhood
of their centre implies concentration at every derivative blow-up point. Hofer's lemma finds
such an image neighbourhood at a scale on which the centred derivative has a prescribed size. -/
theorem eventually_area_ge_of_fderivWithin_tendsto_atTop
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {u : ℕ → ℂ → F} (hu : ∀ n, ContDiffOn ℝ 1 (u n) S)
    {e : ℕ → ℂ → ℝ} (he : ∀ n, ∀ z ∈ S, 0 ≤ e n z)
    (hint : ∀ n, IntegrableOn (e n) S)
    {η δ B R : ℝ} (hη : 0 < η) (hB : 0 < B) (hR : 0 < R)
    (hmv : ∀ n, ∀ x ∈ S, ∀ r ∈ Ioo 0 R, MapsTo (u n) (ball x r ∩ S) (ball (u n x) η) →
      (∫ z in ball x r ∩ S, e n z) < δ →
      r ^ 2 * ‖fderivWithin ℝ (u n) S x‖ ^ 2 ≤ B * ∫ z in ball x r ∩ S, e n z)
    {z : ℕ → ℂ} {x : ℂ} (hz : ∀ n, z n ∈ S) (hlim : Tendsto z atTop (𝓝 x))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (u n) S (z n)‖) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, min δ ((η / 3) ^ 2 / B) ≤ ∫ y in ball x ε ∩ S, e n y := by
  let c := η / 3
  have hc : 0 < c := by dsimp [c]; positivity
  let d (n : ℕ) (y : ℂ) := ‖fderivWithin ℝ (u n) S y‖
  have hdn (n : ℕ) : ContinuousOn (d n) S :=
    ((hu n).continuousOn_fderivWithin huniq le_rfl).norm
  let q := min R (ε / 8)
  have hq : 0 < q := lt_min hR (by positivity)
  have : CompleteSpace S := hS.completeSpace_coe
  filter_upwards [(tendsto_atTop.1 hblow) (c / q + 1),
    hlim.eventually (ball_mem_nhds x (half_pos hε))] with n hn hzn
  change c / q + 1 ≤ d n (z n) at hn
  have hd : 0 < d n (z n) := (div_pos hc hq).trans
    (lt_of_lt_of_le (lt_add_one _) hn)
  let τ := c / d n (z n)
  have hτ : 0 < τ := div_pos hc hd
  have hτq : τ < q := by
    apply (div_lt_iff₀ hd).2
    rw [mul_comm q]
    exact (div_lt_iff₀ hq).1 (lt_of_lt_of_le (lt_add_one _) hn)
  obtain ⟨s, hs, y, hsτ, hyz, hprod, hbound⟩ :=
    hofer (X := S) ⟨z n, hz n⟩ τ hτ (hdn n).domRestrict (fun _ ↦ norm_nonneg _)
  change τ * d n (z n) ≤ s * d n y at hprod
  rw [div_mul_cancel₀ c hd.ne'] at hprod
  have hdy : 0 < d n y := by
    by_contra! h
    exact hc.not_ge (hprod.trans (mul_nonpos_of_nonneg_of_nonpos hs.le h))
  let r := c / d n y
  have hr : 0 < r := div_pos hc hdy
  have hrs : r ≤ s := (div_le_iff₀ hdy).2 hprod
  have hrq : r < q := (hrs.trans hsτ).trans_lt hτq
  have hrprod : r * d n y = c := div_mul_cancel₀ _ hdy.ne'
  have hm : MapsTo (u n) (ball (y : ℂ) r ∩ S) (ball (u n y) η) := by
    intro w hw
    let T := closedBall (y : ℂ) r ∩ S
    have hyT : (y : ℂ) ∈ T := ⟨mem_closedBall_self hr.le, y.2⟩
    have hwT : w ∈ T := ⟨ball_subset_closedBall hw.1, hw.2⟩
    have hb (a : ℂ) (ha : a ∈ T) : d n a ≤ 2 * d n y := by
      apply hbound ⟨a, ha.2⟩
      rw [Subtype.dist_eq, dist_comm]
      exact (mem_closedBall.1 ha.1).trans hrs
    have hcT := (convex_closedBall (y : ℂ) r).inter hconv
    have hdist : dist (u n w) (u n y) ≤ (2 * d n y) * dist w y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact hcT.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := u n) (f' := fderivWithin ℝ (u n) S)
        (fun a (ha : a ∈ T) ↦ ((hu n).differentiableOn_one a ha.2).hasFDerivWithinAt
          |>.mono inter_subset_right) hb hyT hwT
    refine mem_ball.2 (hdist.trans_lt ?_)
    calc
      2 * d n y * dist w y ≤ 2 * d n y * r :=
        mul_le_mul_of_nonneg_left (mem_ball.1 hw.1).le (by positivity)
      _ = 2 * c := by rw [mul_assoc (2 : ℝ), mul_comm (d n y) r, hrprod]
      _ < η := by dsimp [c]; linarith
  have henergy : min δ (c ^ 2 / B) ≤ ∫ a in ball (y : ℂ) r ∩ S, e n a := by
    by_contra! hsmall
    have hh := hmv n y y.2 r ⟨hr, hrq.trans_le (min_le_left _ _)⟩ hm
      (hsmall.trans_le (min_le_left _ _))
    change r ^ 2 * d n y ^ 2 ≤ B * ∫ a in ball (y : ℂ) r ∩ S, e n a at hh
    rw [← mul_pow, hrprod] at hh
    have hlt := (lt_div_iff₀ hB).1 (hsmall.trans_le (min_le_right _ _))
    linarith
  refine henergy.trans (setIntegral_mono_set ((hint n).mono_set inter_subset_right)
    (ae_restrict_of_forall_mem (measurableSet_ball.inter hS.measurableSet)
      (fun w hw ↦ he n w hw.2)) (Eventually.of_forall ?_))
  intro w hw
  refine ⟨mem_ball.2 ?_, hw.2⟩
  have hτ' : τ < ε / 8 := hτq.trans_le (min_le_right _ _)
  have hr' : r ≤ τ := hrs.trans hsτ
  rw [Subtype.dist_eq] at hyz
  linarith [dist_triangle w (y : ℂ) x, dist_triangle (y : ℂ) (z n) x, mem_ball.1 hw.1,
    mem_ball.1 hzn]

/-- Arzelà–Ascoli for the within derivatives, including at the edge of a closed convex source.
The input sequence already converges pointwise, and its derivatives are equicontinuous and
pointwise bounded off a finite set. The limit is C¹ there and its derivative is the locally
uniform limit of the extracted derivatives. -/
theorem exists_C1_subseq_of_equicontinuousOn_fderivWithin
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    (Z : Finset ℂ) {u : ℕ → ℂ → F} {v : ℂ → F}
    (hu : ∀ n, DifferentiableOn ℝ (u n) S)
    (hv : ∀ x ∈ S \ (Z : Set ℂ), Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hequi : EquicontinuousOn (fun n ↦ fderivWithin ℝ (u n) S) (S \ ↑Z))
    (hbd : ∀ x ∈ S \ (Z : Set ℂ), ∃ B, ∀ n, ‖fderivWithin ℝ (u n) S x‖ ≤ B) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ContDiffOn ℝ 1 v (S \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (u (ψ n)) S)
        (fderivWithin ℝ v (S \ ↑Z)) atTop (S \ ↑Z) := by
  obtain ⟨ψ, D, hψ, hDc, hD⟩ := exists_relative_subsequence hS Z hequi (fun x hx ↦ by
    obtain ⟨B, hB⟩ := hbd x hx
    exact ⟨closedBall 0 B, isCompact_closedBall _ _, fun n ↦ mem_closedBall_zero_iff.2 (hB n)⟩)
  have hderiv : ∀ x ∈ S \ (Z : Set ℂ), HasFDerivWithinAt v (D x) (S \ ↑Z) x := by
    intro x hx
    obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 Z.finite_toSet.isClosed.isOpen_compl x hx.2
    have hsub : S ∩ ball x r ⊆ S \ ↑Z := fun z hz ↦ ⟨hz.1, hrZ hz.2⟩
    have hd := (hconv.inter (convex_ball x r)).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
      (hD.mono hsub)
      (fun n z hz ↦ ((hu (ψ n) z hz.1).hasFDerivWithinAt).mono inter_subset_left)
      (fun z hz ↦ (hv z (hsub hz)).comp hψ.tendsto_atTop) ⟨hx.1, mem_ball_self hr⟩
    exact hd.mono_of_mem_nhdsWithin (mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds x hr)))
      fun z hz ↦ ⟨hz.1.1, hz.2⟩)
  have huniq' := huniq.inter Z.finite_toSet.isClosed.isOpen_compl
  have hfd : EqOn (fderivWithin ℝ v (S \ ↑Z)) D (S \ ↑Z) := fun x hx ↦
    (hderiv x hx).fderivWithin (huniq' x hx)
  refine ⟨ψ, hψ, ?_, hD.congr_right fun x hx ↦ (hfd hx).symm⟩
  exact (contDiffOn_succ_iff_fderivWithin (n := 0) huniq').2
    ⟨fun x hx ↦ (hderiv x hx).differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hDc.congr hfd)⟩

/-- Derivative equicontinuity within a coordinate patch is preserved by a sequence of
smooth changes of target coordinates whose derivatives along the curves are bounded and
equicontinuous. The chain rule uses the within derivative of each curve, also at the edge. -/
theorem equicontinuousWithinAt_fderivWithin_comp_of_equicontinuousWithinAt
    {ι V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set ℂ} (hS : UniqueDiffOn ℝ S) {x : ℂ} (hx : x ∈ S)
    {u : ι → ℂ → V} {g : ι → V → W}
    (hu : ∀ i, DifferentiableOn ℝ (u i) S)
    (hg : ∀ i, ∀ y ∈ S, DifferentiableAt ℝ (g i) (u i y))
    (hDu : EquicontinuousWithinAt (fun i ↦ fderivWithin ℝ (u i) S) S x)
    (hDg : EquicontinuousWithinAt (fun i y ↦ fderiv ℝ (g i) (u i y)) S x)
    {B : ℝ} (hb : ∀ i, ‖fderivWithin ℝ (u i) S x‖ ≤ B ∧ ‖fderiv ℝ (g i) (u i x)‖ ≤ B) :
    EquicontinuousWithinAt (fun i ↦ fderivWithin ℝ (g i ∘ u i) S) S x := by
  let D (i : ι) := fderivWithin ℝ (u i) S
  let G (i : ι) (y : ℂ) := fderiv ℝ (g i) (u i y)
  have hchain (i : ι) (y : ℂ) (hy : y ∈ S) :
      fderivWithin ℝ (g i ∘ u i) S y = (G i y).comp (D i y) :=
    ((hg i y hy).hasFDerivAt.comp_hasFDerivWithinAt y
      (hu i y hy).hasFDerivWithinAt).fderivWithin (hS y hy)
  let C := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  let r := min 1 (ε / (3 * C))
  have hr : 0 < r := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [self_mem_nhdsWithin,
    Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1 hDu r hr,
    Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right.1 hDg r hr] with y hy hdu hdg i
  have hf : ‖D i x - D i y‖ < r := by simpa only [dist_eq_norm, D] using hdu i
  have hg' : ‖G i x - G i y‖ < r := by simpa only [dist_eq_norm, G] using hdg i
  have hDy : ‖D i y‖ ≤ C := by
    calc
      _ = ‖D i y - D i x + D i x‖ := by rw [sub_add_cancel]
      _ ≤ ‖D i y - D i x‖ + ‖D i x‖ := norm_add_le _ _
      _ ≤ 1 + |B| := by
        rw [norm_sub_rev]
        exact add_le_add (hf.le.trans (min_le_left _ _)) ((hb i).1.trans (le_abs_self _))
      _ = C := add_comm _ _
  have hGx : ‖G i x‖ ≤ C := (hb i).2.trans (by dsimp [C]; linarith [le_abs_self B])
  rw [hchain i x hx, hchain i y hy, dist_eq_norm,
    show (G i x).comp (D i x) - (G i y).comp (D i y) =
      (G i x).comp (D i x - D i y) + (G i x - G i y).comp (D i y) by
        rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
        abel]
  refine (norm_add_le _ _).trans_lt ?_
  have h₁ := (ContinuousLinearMap.opNorm_comp_le (G i x) (D i x - D i y)).trans
    (mul_le_mul_of_nonneg_right hGx (norm_nonneg _))
  have h₂ := (ContinuousLinearMap.opNorm_comp_le (G i x - G i y) (D i y)).trans
    (mul_le_mul_of_nonneg_left hDy (norm_nonneg _))
  have hr' : r * (3 * C) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith [mul_lt_mul_of_pos_left hf hC, mul_lt_mul_of_pos_right hg' hC,
    mul_nonneg hC.le hr.le]

end JainFirst
