module

public import JainFirst.CompactnessG3dBoundaryEstimate
public import JainFirst.CompactnessG3dManifold
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# Interior derivative equicontinuity for convergent discs

Near an interior point, use a smooth retraction onto the embedded manifold to
read the maps in fixed target coordinates. The Cauchy–Riemann equation gives a
uniform bound for their Laplacians, so the derivatives are equicontinuous.
-/

public noncomputable section

open ContinuousLinearMap Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Laplacian Manifold Topology

namespace JainFirst

local notation "𝔻" => closedBall (0 : ℂ) 1

private theorem equicontinuousWithinAt_of_joint_tendsto {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y} {S : Set X} {x : X}
    (hx : x ∈ S) {y : Y}
    (h : Tendsto (fun p : ℕ × X ↦ f p.1 p.2) (atTop ×ˢ 𝓝[S] x) (𝓝 y))
    (hf : ∀ n, ContinuousWithinAt (f n) S x) : EquicontinuousWithinAt f S x := by
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right]
  intro ε hε
  obtain ⟨p, hp, q, hq, hnear⟩ := eventually_prod_iff.1
    (h.eventually (ball_mem_nhds y (half_pos hε)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  have hsmall : ∀ᶠ z in 𝓝[S] x, ∀ n : Fin N, dist (f n x) (f n z) < ε :=
    eventually_all.2 fun n ↦
      ((hf n).tendsto.eventually (ball_mem_nhds _ hε)).mono fun z hz ↦ by
        simpa only [mem_ball, dist_comm] using hz
  filter_upwards [hq, hsmall] with z hz hfz n
  by_cases hn : N ≤ n
  · have hxq := mem_of_mem_nhdsWithin hx hq
    have ha := mem_ball.1 (hnear (hN n hn) hxq)
    have hb := mem_ball.1 (hnear (hN n hn) hz)
    have ht := dist_triangle_right (f n x) (f n z) y
    linarith
  · exact hfz ⟨n, Nat.lt_of_not_ge hn⟩

private theorem equicontinuousWithinAt_of_tail {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y} {S : Set X} {x : X}
    {N : ℕ} (h : EquicontinuousWithinAt (fun n ↦ f (n + N)) S x)
    (hf : ∀ n, ContinuousWithinAt (f n) S x) : EquicontinuousWithinAt f S x := by
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at h ⊢
  intro ε hε
  have hs : ∀ᶠ z in 𝓝[S] x, ∀ n : Fin N, dist (f n x) (f n z) < ε :=
    eventually_all.2 fun n ↦
      ((hf n).tendsto.eventually (ball_mem_nhds _ hε)).mono fun z hz ↦ by
        simpa only [mem_ball, dist_comm] using hz
  filter_upwards [h ε hε, hs] with z hz hzs n
  by_cases hn : N ≤ n
  · simpa only [Nat.sub_add_cancel hn] using hz (n - N)
  · exact hzs ⟨n, Nat.lt_of_not_ge hn⟩

private theorem tendsto_values_of_tendstoLocallyUniformlyOn {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℕ → X → Y} {w : X → Y} {S : Set X}
    {x : X} (hx : x ∈ S) (hlim : TendstoLocallyUniformlyOn f w atTop S)
    (hw : ContinuousWithinAt w S x) :
    Tendsto (fun p : ℕ × X ↦ f p.1 p.2) (atTop ×ˢ 𝓝[S] x) (𝓝 (w x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨V, hV, hnear⟩ := (Metric.tendstoLocallyUniformlyOn_iff.1 hlim)
    (ε / 2) (half_pos hε) x hx
  have hclose : ∀ᶠ z in 𝓝[S] x, z ∈ V ∧ dist (w z) (w x) < ε / 2 := by
    filter_upwards [hV, hw.tendsto.eventually (ball_mem_nhds _ (half_pos hε))] with z hz hd
    exact ⟨hz, hd⟩
  refine eventually_prod_iff.2 ⟨_, hnear, _, hclose, ?_⟩
  intro n hn z hz
  have ht := dist_triangle (f n z) (w z) (w x)
  linarith [hn z hz.1, hz.2, dist_comm (f n z) (w z)]

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem extChart_cauchyRiemann {u : ℂ → M} {S : Set ℂ} {x : ℂ} {y : M}
    (hS : UniqueDiffWithinAt ℝ S x) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u S x)
    (hx : u x ∈ (extChartAt I y).source) (J : SmoothAlmostComplexStructure I M)
    (hCR : mfderivWithin 𝓘(ℝ, ℂ) I u S x Complex.I =
      J (u x) (mfderivWithin 𝓘(ℝ, ℂ) I u S x (1 : ℂ))) :
    fderivWithin ℝ (extChartAt I y ∘ u) S x Complex.I =
      J.inChart y (extChartAt I y (u x)) (fderivWithin ℝ (extChartAt I y ∘ u) S x 1) := by
  let χ := extChartAt I y
  have hdχ := mdifferentiableAt_extChartAt (I := I) (x := y)
    (by simpa only [extChartAt_source I] using hx)
  have hcomp := mfderivWithin_comp (u := univ) x hdχ.mdifferentiableWithinAt hu
    (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hcomp
  let d : ℂ →L[ℝ] TangentSpace I (u x) := mfderivWithin 𝓘(ℝ, ℂ) I u S x
  let dχ := mfderiv I 𝓘(ℝ, E) χ (u x)
  have hc (q : ℂ) : fderivWithin ℝ (χ ∘ u) S x q = dχ (d q) :=
    DFunLike.congr_fun hcomp (show TangentSpace 𝓘(ℝ, ℂ) x from q)
  have hi : mfderivWithin 𝓘(ℝ, E) I χ.symm (range I) (χ (u x)) (dχ (d 1)) = d 1 :=
    DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx) (d 1)
  have h := J.inChart_extChartAt_apply_eq_mfderiv y hx (dχ (d 1))
  change J.inChart y (χ (u x)) (dχ (d 1)) =
    dχ (J (u x) (mfderivWithin 𝓘(ℝ, E) I χ.symm (range I) (χ (u x)) (dχ (d 1)))) at h
  change fderivWithin ℝ (χ ∘ u) S x Complex.I = J.inChart y (χ (u x))
    (fderivWithin ℝ (χ ∘ u) S x 1)
  rw [hc Complex.I, hc 1, h, hi]
  exact congrArg dχ hCR

/-- At an interior point away from the exceptional set, locally uniform convergence in a
smooth embedding and local derivative bounds imply equicontinuity of the derivatives.
Spatial C¹ convergence of the almost complex coefficients suffices. -/
theorem equicontinuousWithinAt_embedded_fderivWithin_of_interior_disc
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {u : ℕ → ℂ → M} {J : ℕ → SmoothAlmostComplexStructure I M}
    {J₀ : SmoothAlmostComplexStructure I M} {Z : Finset ℂ} {w : ℂ → W}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u n) 𝔻)
    (hCR : ∀ n, ∀ z ∈ 𝔻, mfderivWithin 𝓘(ℝ, ℂ) I (u n) 𝔻 z Complex.I =
      J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) I (u n) 𝔻 z (1 : ℂ)))
    (hconv : ∀ (y : M) z, z ∈ (extChartAt I y).target →
      TendstoContDiffAt ℝ 1 (fun n ↦ (J n).inChart y) (J₀.inChart y) atTop z)
    (hw : ContinuousOn w (𝔻 \ ↑Z)) (hwM : MapsTo w (𝔻 \ ↑Z) (range e))
    (hlim : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) w atTop (𝔻 \ ↑Z))
    (hbd : ∀ K, IsCompact K → K ⊆ 𝔻 \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) 𝔻 z‖ ≤ C)
    {x : ℂ} (hx : x ∈ interior 𝔻 \ ↑Z) :
    EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (e ∘ u n) 𝔻) (𝔻 \ ↑Z) x := by
  let Ω := interior 𝔻 \ (Z : Set ℂ)
  have hΩ : IsOpen Ω := isOpen_interior.sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ 𝔻 \ (Z : Set ℂ) := sdiff_subset_sdiff_left interior_subset
  let f (n : ℕ) := e ∘ u n
  have huniq : UniqueDiffOn ℝ 𝔻 := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)
  have hF : ∀ n, ContDiffOn ℝ 2 (f n) 𝔻 := fun n ↦ contMDiffOn_iff_contDiffOn.mp
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by norm_num)))
  have hval := tendsto_values_of_tendstoLocallyUniformlyOn hx (hlim.mono hΩS)
    (hw.continuousWithinAt (hΩS hx) |>.mono hΩS)
  rw [hΩ.nhdsWithin_eq hx] at hval
  obtain ⟨p, hp⟩ := hwM (hΩS hx)
  rw [← hp] at hval
  let χ := extChartAt I p
  obtain ⟨V, hV, hpV, r, hr, hre⟩ :=
    (he'.isImmersionAt p).exists_contMDiffOn_retraction he
  let Q := V ∩ r ⁻¹' χ.source
  have hχ : IsOpen χ.source := isOpen_extChartAt_source p
  have hQ : IsOpen Q := hr.continuousOn.isOpen_inter_preimage hV hχ
  have hpQ : e p ∈ Q := ⟨hpV, by
    change r (e p) ∈ χ.source
    rw [hre _ hpV]
    exact mem_extChartAt_source _⟩
  let q := χ ∘ r
  have hχ' : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have hq : ContDiffOn ℝ 2 q Q := contMDiffOn_iff_contDiffOn.mp
    ((hχ'.comp (hr.mono inter_subset_left) (fun _ hz ↦ hz.2)).of_le (by simp))
  let g (n : ℕ) := χ ∘ u n
  have hQmem := hval.eventually (hQ.mem_nhds hpQ)
  have hgval : Tendsto (fun p : ℕ × ℂ ↦ g p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (χ p)) := by
    have h := ((hq.contDiffAt (hQ.mem_nhds hpQ)).continuousAt.tendsto.comp hval)
    rw [show q (e p) = χ p from congrArg χ (hre p hpV)] at h
    refine h.congr' ?_
    filter_upwards [hQmem] with a ha
    exact congrArg χ (hre (u a.1 a.2) ha.1)
  let A (n : ℕ) := (J n).inChart p
  let p₀ := χ p
  have hA := hconv p p₀ (mem_extChartAt_target p)
  have hgpair : Tendsto (fun a : ℕ × ℂ ↦ (a.1, g a.1 a.2)) (atTop ×ˢ 𝓝 x)
      (atTop ×ˢ 𝓝 p₀) := tendsto_fst.prodMk hgval
  let Cq := ‖fderiv ℝ q (e p)‖ + 1
  let C₀ := ‖J₀.inChart p p₀‖ + 1
  let C₁ := ‖fderiv ℝ (J₀.inChart p) p₀‖ + 1
  have hqD := ((hq.contDiffAt (hQ.mem_nhds hpQ)).continuousAt_fderiv (by norm_num)).tendsto
    |>.comp hval
  have hnorm : ∀ᶠ a : ℕ × ℂ in atTop ×ˢ 𝓝 x,
      ‖fderiv ℝ q (f a.1 a.2)‖ ≤ Cq ∧ ‖A a.1 (g a.1 a.2)‖ ≤ C₀ ∧
      ‖fderiv ℝ (A a.1) (g a.1 a.2)‖ ≤ C₁ := by
    filter_upwards [hqD.norm.eventually (gt_mem_nhds (lt_add_one _)),
      (hA.tendsto.comp hgpair).norm.eventually (gt_mem_nhds (lt_add_one _)),
      ((hA.tendsto_fderiv le_rfl).comp hgpair).norm.eventually (gt_mem_nhds (lt_add_one _))]
      with a ha hb hc
    exact ⟨ha.le, hb.le, hc.le⟩
  obtain ⟨P, hP, X, hX, hlocal⟩ := eventually_prod_iff.1 (hQmem.and hnorm)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hP
  have hXΩ : {z | X z} ∩ Ω ∈ 𝓝 x := inter_mem hX (hΩ.mem_nhds hx)
  obtain ⟨ρ, hρ, hρX⟩ := Metric.mem_nhds_iff.1 hXΩ
  let U := ball x (ρ / 2)
  let K := closedBall x (ρ / 2)
  have hKU : K ⊆ Ω := fun z hz ↦ (hρX (closedBall_subset_ball (half_lt_self hρ) hz)).2
  have hUΩ : U ⊆ Ω := ball_subset_closedBall.trans hKU
  have hUD : U ⊆ 𝔻 := fun z hz ↦ interior_subset (hUΩ hz).1
  have hUX : U ⊆ {z | X z} := fun z hz ↦ (hρX (ball_subset_ball (half_lt_self hρ).le hz)).1
  have hxU : x ∈ U := mem_ball_self (half_pos hρ)
  obtain ⟨B₀, hB₀⟩ := hbd K (isCompact_closedBall _ _) (hKU.trans hΩS)
  let B := Cq * |B₀|
  let s (n : ℕ) := n + N
  have hs : StrictMono s := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hl (n : ℕ) (z : ℂ) (hz : z ∈ U) := hlocal (hN (s n) (Nat.le_add_left _ _)) (hUX hz)
  have hfq (n : ℕ) (z : ℂ) (hz : z ∈ U) : g (s n) z = q (f (s n) z) :=
    (congrArg χ (hre (u (s n) z) (hl n z hz).1.1)).symm
  have hχmem (n : ℕ) (z : ℂ) (hz : z ∈ U) : u (s n) z ∈ χ.source := by
    have h := (hl n z hz).1.2
    change r (e (u (s n) z)) ∈ χ.source at h
    rwa [hre _ (hl n z hz).1.1] at h
  have hg (n : ℕ) : ContDiffOn ℝ 2 (g (s n)) U := contMDiffOn_iff_contDiffOn.mp
    ((hχ'.of_le (by simp)).comp (((hu (s n)).mono hUD).of_le (by norm_num)) (hχmem n))
  have hD (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖fderiv ℝ (g (s n)) z‖ ≤ B := by
    have hqz := (hq.contDiffAt (hQ.mem_nhds (hl n z hz).1)).differentiableAt (by norm_num)
    have hzD := mem_interior_iff_mem_nhds.1 (hUΩ hz).1
    have hfz := ((hF (s n)).contDiffAt hzD).differentiableAt (by norm_num)
    have h := (hqz.hasFDerivAt.comp z hfz.hasFDerivAt).fderiv
    have hqf : q ∘ f (s n) =ᶠ[𝓝 z] g (s n) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hfq n w hw).symm
    rw [← hqf.fderiv_eq, h]
    rw [← fderivWithin_of_mem_nhds (f := f (s n)) hzD]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hl n z hz).2.1
      ((hB₀ (s n) z (ball_subset_closedBall hz)).trans (le_abs_self _)) (norm_nonneg _) (by
        dsimp [Cq]; positivity))
  let C (n : ℕ) := A (s n) ∘ g (s n)
  have hCA (n : ℕ) (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℝ (A (s n)) (g (s n) z) := by
    have hzN := (isOpen_extChartAt_target p).mem_nhds (χ.map_source (hχmem n z hz))
    exact (((J (s n)).contDiffOn_inChart p).contDiffAt hzN).differentiableAt (by simp)
  have hCD (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖fderiv ℝ (C n) z‖ ≤ C₁ * B := by
    rw [fderiv_comp z (hCA n z hz)
      (((hg n).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))]
    exact (opNorm_comp_le _ _).trans (mul_le_mul (hl n z hz).2.2.2 (hD n z hz)
      (norm_nonneg _) (by dsimp [C₁]; positivity))
  have hΔ (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖Δ (g (s n)) z‖ ≤ C₁ * B ^ 2 * (1 + C₀) := by
    have hgz := (hg n).contDiffAt (isOpen_ball.mem_nhds hz)
    have hdiff := hgz.differentiableAt (by norm_num)
    have hAC := (hCA n z hz).comp z hdiff
    have heq : (fun w ↦ fderiv ℝ (g (s n)) w Complex.I) =ᶠ[𝓝 z]
        fun w ↦ C n w (fderiv ℝ (g (s n)) w 1) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [← fderivWithin_of_mem_nhds (f := g (s n)) (mem_interior_iff_mem_nhds.1 (hUΩ hw).1)]
      exact extChart_cauchyRiemann (huniq w (interior_subset (hUΩ hw).1))
        ((hu (s n)).mdifferentiableOn (by norm_num) w (interior_subset (hUΩ hw).1))
        (hχmem n w hw) (J (s n)) (hCR (s n) w (interior_subset (hUΩ hw).1))
    rw [laplacian_eq_of_fderiv_I_eq hgz hAC
      ((J (s n)).inChart_inChart p (χ.map_source (hχmem n z hz))) heq]
    have h₁ := (fderiv ℝ (g (s n)) z).le_opNorm (1 : ℂ)
    rw [norm_one, mul_one] at h₁
    have h₁' := h₁.trans (hD n z hz)
    have hi := (fderiv ℝ (C n) z).le_opNorm Complex.I
    have hI : ‖fderiv ℝ (C n) z Complex.I‖ ≤ C₁ * B := by
      rw [Complex.norm_I, mul_one] at hi
      exact hi.trans (hCD n z hz)
    have hOne : ‖fderiv ℝ (C n) z (1 : ℂ)‖ ≤ C₁ * B := by
      simpa only [norm_one, mul_one] using
        ((fderiv ℝ (C n) z).le_opNorm (1 : ℂ)).trans
          (mul_le_mul_of_nonneg_right (hCD n z hz) (norm_nonneg _))
    refine (norm_add_le _ _).trans ?_
    calc
      _ ≤ (C₁ * B) * B + C₀ * ((C₁ * B) * B) := by
        apply add_le_add
        · exact ((fderiv ℝ (C n) z Complex.I).le_opNorm _).trans (by gcongr)
        · apply ((C n z).le_opNorm _).trans
          have hc : ‖C n z‖ ≤ C₀ := (hl n z hz).2.2.1
          have hd := ((fderiv ℝ (C n) z (1 : ℂ)).le_opNorm _).trans
            (mul_le_mul hOne h₁' (norm_nonneg _) ((norm_nonneg _).trans hOne))
          gcongr
      _ = C₁ * B ^ 2 * (1 + C₀) := by ring
  have hgd : EquicontinuousOn (fun i ↦ fderiv ℝ (g (s i))) U :=
    equicontinuousOn_fderiv_of_locally_bounded_laplacian_finiteDimensional
      isOpen_ball hg (fun _ _ hK ↦ ⟨max B (C₁ * B ^ 2 * (1 + C₀)), fun n z hz ↦
        ⟨(hD n z (hK hz)).trans (le_max_left _ _), (hΔ n z (hK hz)).trans (le_max_right _ _)⟩⟩)
  let b := e ∘ χ.symm
  have hb : ContDiffOn ℝ 2 b χ.target := contMDiffOn_iff_contDiffOn.mp
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).of_le (by simp)))
  have hbt (n : ℕ) (z : ℂ) (hz : z ∈ U) : g (s n) z ∈ χ.target :=
    χ.map_source (hχmem n z hz)
  have hbD (n : ℕ) (z : ℂ) (hz : z ∈ U) :=
    hb.contDiffAt ((isOpen_extChartAt_target p).mem_nhds (hbt n z hz))
  have hDj : Tendsto (fun a : ℕ × ℂ ↦ fderiv ℝ b (g (s a.1) a.2)) (atTop ×ˢ 𝓝[U] x)
      (𝓝 (fderiv ℝ b p₀)) := by
    rw [isOpen_ball.nhdsWithin_eq hxU]
    have ht := hb.contDiffAt ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
    exact (ht.continuousAt_fderiv (by norm_num)).tendsto.comp
      (hgval.comp (hs.tendsto_atTop.prodMap tendsto_id))
  have heb := equicontinuousWithinAt_of_joint_tendsto hxU hDj fun n ↦
    ((hbD n x hxU).continuousAt_fderiv (by norm_num)).comp_continuousWithinAt
      ((hg n).continuousOn x hxU)
  have hbb : ∃ D, ∀ n, ‖fderiv ℝ b (g (s n) x)‖ ≤ D := by
    have ht := hDj.comp (tendsto_id.prodMk (tendsto_const_nhdsWithin hxU))
    obtain ⟨D, hD⟩ := (isBounded_range_of_tendsto _ ht).exists_norm_le
    exact ⟨D, fun n ↦ hD _ (mem_range_self n)⟩
  obtain ⟨D, hDB⟩ := hbb
  have hdU (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      fderivWithin ℝ (g (s n)) U z = fderiv ℝ (g (s n)) z :=
    fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)
  have hDg : EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (g (s n)) U) U x := by
    have hxD := hgd x hxU
    rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hxD ⊢
    intro ε hε
    filter_upwards [hxD ε hε, self_mem_nhdsWithin] with z hz hzU n
    simpa only [hdU n x hxU, hdU n z hzU] using hz n
  have hcomp : EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (b ∘ g (s n)) U) U x :=
    equicontinuousWithinAt_fderivWithin_comp_of_equicontinuousWithinAt
      isOpen_ball.uniqueDiffOn hxU (fun n ↦ (hg n).differentiableOn (by norm_num))
      (fun n z hz ↦ (hbD n z hz).differentiableAt (by norm_num)) hDg heb
      (B := max B D) (fun n ↦ ⟨(hdU n x hxU ▸ hD n x hxU).trans (le_max_left _ _),
        (hDB n).trans (le_max_right _ _)⟩)
  have heq (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      fderivWithin ℝ (b ∘ g (s n)) U z = fderivWithin ℝ (f (s n)) 𝔻 z := by
    have hfg : EqOn (b ∘ g (s n)) (f (s n)) U := fun w hw ↦
      congrArg e (χ.left_inv (hχmem n w hw))
    rw [fderivWithin_congr' hfg hz, fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hUΩ hz).1)]
  suffices he : EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (f n) 𝔻) U x by
    unfold EquicontinuousWithinAt at he ⊢
    have hS : 𝔻 \ (Z : Set ℂ) ∈ 𝓝 x := mem_of_superset (hΩ.mem_nhds hx) hΩS
    rwa [nhdsWithin_eq_nhds.2 hS, ← isOpen_ball.nhdsWithin_eq hxU]
  apply equicontinuousWithinAt_of_tail (N := N)
  · rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hcomp ⊢
    intro ε hε
    filter_upwards [hcomp ε hε, self_mem_nhdsWithin] with z hz hzU n
    have hh := hz n
    change dist (fderivWithin ℝ (b ∘ g (s n)) U x)
      (fderivWithin ℝ (b ∘ g (s n)) U z) < ε at hh
    rwa [heq n x hxU, heq n z hzU] at hh
  · intro n
    exact ((hF n).continuousOn_fderivWithin huniq (by norm_num) x
      (interior_subset hx.1)).mono hUD

end JainFirst
