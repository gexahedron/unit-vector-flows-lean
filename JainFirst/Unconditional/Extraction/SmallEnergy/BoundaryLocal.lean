module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEnergy
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryHofer
public import JainFirst.Unconditional.Extraction.SmallEnergy.InteriorRep
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Small energy, boundary: local bounds on small relative balls

The two kinds of local estimates fed into the Hofer argument `sq_mul_sq_le_of_hofer_upperHalf`
(McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 with the chart-free argument of
§4.2–4.3): on a relative ball `B_a(x') ∩ H` whose image lies in one chart window,
`a² ‖d(ι ∘ u)(x')‖² ≤ K (r² + E)`, where `E` is the energy over the ambient relative square
`B_r(z₀) ∩ H`.

* `exists_interior_local_bound`: when `x'` is at height at least `a/8`, from the interior
  estimate (Lemma 4.3.1 (i)) on the square of radius `a/16` about `x'`.
* `exists_boundary_local_bound`: when `x'` is below height `a/8`, from the boundary estimate
  (Lemma 4.3.1 (ii)) on the half-disc of radius `a/2` centred at the edge point below `x'`
  (`exists_local_chart_boundary_estimate`).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Common

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- The energy over a subset of a relative square is at most the energy over the square, when
the density is nonnegative off the edge. -/
theorem setIntegral_le_relSquare {f : ℝ × ℝ → ℝ} {S T : Set (ℝ × ℝ)} (hST : S ⊆ T)
    (hT : MeasurableSet T) (hf : IntegrableOn f T) (hf0 : ∀ y ∈ T, y.2 ≠ 0 → 0 ≤ f y) :
    ∫ y in S, f y ≤ ∫ y in T, f y := by
  have hnull : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 0 := by
    rw [ae_iff]; simpa using volume_setOf_snd_eq_zero
  refine setIntegral_mono_set hf ?_ (Eventually.of_forall hST)
  rw [EventuallyLE, ae_restrict_iff' hT]
  filter_upwards [hnull] with y hy0 hy using hf0 y hy hy0

omit [FiniteDimensional ℝ E] in
/-- The Floer energy density of a solution is nonnegative off the edge of a relative square. -/
theorem floerEnergyDensity_nonneg_relSquare (hω : ω.IsNondegenerate)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : ℝ × ℝ → M → ℝ} {D : Set (ℝ × ℝ)}
    (hJt : ∀ z ∈ D, ∀ x : M, (hω.symplecticFormAt x).Tames (J z x))
    {u : ℝ × ℝ → M} {z₀ : ℝ × ℝ} {r : ℝ} (hrD : ball z₀ r ∩ upperHalf ⊆ D)
    (heq : ∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J y (u y)) (ω.perturbedMFDeriv Ks Kt u y).toLinearMap) :
    ∀ y ∈ ball z₀ r ∩ upperHalf, y.2 ≠ 0 → 0 ≤ ω.floerEnergyDensity Ks Kt u y := by
  intro y hy hy0
  have hpos : 0 < y.2 := lt_of_le_of_ne (mem_upperHalf.1 hy.2) (Ne.symm hy0)
  exact SmoothTwoForm.floerEnergyDensity_nonneg hω (hJt y (hrD hy) (u y)) (heq y hy.1 hpos)

end Common


section Interior

variable {E H M Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ω : SmoothTwoForm I M}

/-- **Local bound away from the edge** (McDuff–Salamon Lemma 4.3.1 (i), §8.1, Remark 4.3.2). For
every `α ∈ M` there are an open `V ∋ α` and constants such that for every member and every
relative ball `B_a(x') ∩ H` at height `x'.2 ≥ a/8`, inside a relative square `B_r(z₀) ∩ H ⊆ D` on
which `u` solves the equation, with values in `V`, and with small energy,
`a² ‖d(ι ∘ u)(x')‖² ≤ K (r² + E)`. -/
theorem exists_interior_local_bound (hω : ω.IsNondegenerate) {ι : M → Y}
    (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : IsCompact D) (hDU : D ⊆ U) (hDH : D ⊆ upperHalf)
    (hdata : HalfChartDataConverge ω J Ks Kt U)
    (hJt : ∀ p, ∀ z ∈ D, ∀ x : M, (hω.symplecticFormAt x).Tames (J p z x)) (α : M) :
    ∃ V : Set M, IsOpen V ∧ α ∈ V ∧ ∃ δ > 0, ∃ K ≥ 0,
      ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ x' : ℝ × ℝ⦄ ⦃r a : ℝ⦄,
      0 < a → a ≤ r → x' ∈ upperHalf → a / 8 ≤ x'.2 →
      ball x' a ∩ upperHalf ⊆ ball z₀ r → ball z₀ r ∩ upperHalf ⊆ D →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p y (u y)) (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball x' a ∩ upperHalf, u y ∈ V) →
      r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      a ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf x'‖ ^ 2 ≤
        K * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  set χ := extChartAt I α with hχ_def
  obtain ⟨ρ, hρ, hρK⟩ := exists_closedBall_subset_extChartAt_target (I := I) α
  set Kw := closedBall (χ α) ρ with hKw_def
  set V := χ.source ∩ χ ⁻¹' ball (χ α) ρ with hV_def
  have hVo : IsOpen V := isOpen_extChartAt_preimage' α isOpen_ball
  have hαV : α ∈ V := ⟨mem_extChartAt_source α, mem_ball_self hρ⟩
  obtain ⟨Ĵ, Xs, Xt, hĴ, hXs, hXt, hĴc, hXsc, hXtc, hagree⟩ := hdata α
  have hW : IsOpen (U ×ˢ χ.target) := hU.prod (isOpen_extChartAt_target α)
  have hDKW : D ×ˢ Kw ⊆ U ×ˢ χ.target := prod_mono hDU hρK
  have hagD : ∀ p, ∀ q ∈ D ×ˢ Kw, Ĵ p q = Floer.almostComplexInChartAt I α (J p) q ∧
      Xs p q = ω.hamiltonianVectorFieldInChartAt α (Ks p) q ∧
      Xt p q = ω.hamiltonianVectorFieldInChartAt α (Kt p) q := fun p q hq ↦
    hagree p q ⟨⟨hDU hq.1, hDH hq.1⟩, hρK hq.2⟩
  obtain ⟨δα, hδα, Cα, hCα, hmv⟩ := exists_uniform_sq_mul_floerEnergyDensity_le_rep hω α
    (Ĵ := Ĵ) (Xs := Xs) (Xt := Xt) hW hĴ (fun p ↦ (hXs p).of_le (by norm_num))
    (fun p ↦ (hXt p).of_le (by norm_num)) hD (isCompact_closedBall _ _) hρK hDKW
    (fun q hq ↦ hĴc q (hDKW hq)) (fun q hq ↦ (hXsc q (hDKW hq)).of_le (by norm_num))
    (fun q hq ↦ (hXtc q (hDKW hq)).of_le (by norm_num)) hagD
    (fun p z hz y _ ↦ hJt p z hz _)
  have hcJ (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ Kw) : ContDiffAt ℝ 2 (Ĵ p) q :=
    (hĴ p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hcXs (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ Kw) : ContDiffAt ℝ 3 (Xs p) q :=
    (hXs p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hcXt (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ Kw) : ContDiffAt ℝ 3 (Xt p) q :=
    (hXt p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hJcont : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      Floer.almostComplexInChartAt I α (J q.1) q.2) (univ ×ˢ (D ×ˢ Kw)) :=
    (continuousOn_onePoint_apply hcJ fun q hq ↦ hĴc q (hDKW hq)).congr fun q hq ↦
      ((hagD q.1 q.2 hq.2).1).symm
  have hXscont : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Ks q.1) q.2) (univ ×ˢ (D ×ˢ Kw)) :=
    (continuousOn_onePoint_apply hcXs fun q hq ↦ hXsc q (hDKW hq)).congr fun q hq ↦
      ((hagD q.1 q.2 hq.2).2.1).symm
  have hXtcont : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt α (Kt q.1) q.2) (univ ×ˢ (D ×ˢ Kw)) :=
    (continuousOn_onePoint_apply hcXt fun q hq ↦ hXtc q (hDKW hq)).congr fun q hq ↦
      ((hagD q.1 q.2 hq.2).2.2).symm
  obtain ⟨Aα, hAα, Bα, hBα, htr⟩ := exists_uniform_norm_fderiv_comp_sq_le_chart (ω := ω) hι α hD
    (isCompact_closedBall _ _) hρK hJcont hXscont hXtcont
  refine ⟨V, hVo, hαV, δα, hδα, 256 * (Aα * Cα + Bα), by positivity, ?_⟩
  intro p u z₀ x' r a ha har hx'H hx'2 hsub hrD hu heq hint hmaps hE
  set e := ω.floerEnergyDensity (Ks p) (Kt p) u
  set En := ∫ y in ball z₀ r ∩ upperHalf, e y
  set b := a / 16 with hb_def
  have hb : 0 < b := by positivity
  have hball2 : ball x' (2 * b) ⊆ ball x' a ∩ upperHalf := by
    intro y hy
    refine ⟨ball_subset_ball (by linarith) hy, mem_upperHalf.2 ?_⟩
    have h : dist y x' < 2 * b := mem_ball.1 hy
    rw [Prod.dist_eq] at h
    have h2 : |y.2 - x'.2| < 2 * b := by
      have := (le_max_right _ _).trans_lt h; rwa [Real.dist_eq] at this
    have := (abs_lt.1 h2).1
    linarith
  have hball2pos : ∀ y ∈ ball x' (2 * b), 0 < y.2 := by
    intro y hy
    have h : dist y x' < 2 * b := mem_ball.1 hy
    rw [Prod.dist_eq] at h
    have h2 : |y.2 - x'.2| < 2 * b := by
      have := (le_max_right _ _).trans_lt h; rwa [Real.dist_eq] at this
    have := (abs_lt.1 h2).1
    linarith
  have hbsub : ball x' b ⊆ ball x' (2 * b) := ball_subset_ball (by linarith)
  have hrel : ball x' (2 * b) ⊆ ball z₀ r ∩ upperHalf := fun y hy ↦
    ⟨hsub (hball2 hy), (hball2 hy).2⟩
  have hbD : ball x' b ⊆ D := (hbsub.trans hrel).trans hrD
  have hx'b : x' ∈ ball x' b := mem_ball_self hb
  -- Regularity and the chart derivative up to the closed square of radius `b`.
  have hu2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball x' (2 * b)) := hu.mono hrel
  set O' := ball x' (2 * b) ∩ u ⁻¹' χ.source
  have hO' : IsOpen O' :=
    hu2.continuousOn.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source α)
  have hψu : ContDiffOn ℝ 3 (χ ∘ u) O' :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 3)).comp
      (hu2.mono inter_subset_left) fun y hy ↦ by
        rw [mem_preimage, ← extChartAt_source I]; exact hy.2)
  have hclO : closedBall x' b ⊆ O' := fun y hy ↦
    ⟨closedBall_subset_ball (by linarith) hy,
      (hmaps y (hball2 (closedBall_subset_ball (by linarith) hy))).1⟩
  have hcd : ContinuousOn (fun y ↦ fderiv ℝ (χ ∘ u) y stdComplexLineReal) (closedBall x' b) :=
    ((hψu.continuousOn_fderiv_of_isOpen hO' (by norm_num)).clm_apply continuousOn_const).mono hclO
  have hf0 := floerEnergyDensity_nonneg_relSquare hω (hJt p) hrD heq
  have hmeas : MeasurableSet (ball z₀ r ∩ upperHalf) :=
    measurableSet_ball.inter (isClosed_le continuous_const continuous_snd).measurableSet
  have hEsub : ∫ y in ball x' b, e y ≤ En :=
    setIntegral_le_relSquare (hbsub.trans hrel) hmeas hint hf0
  have hE0 : 0 ≤ En := by
    have := setIntegral_le_relSquare (S := ∅) (empty_subset _) hmeas hint hf0
    simpa using this
  have hb2 : b ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hb.le (by linarith) 2
  have hsmall : b ^ 2 + ∫ y in ball x' b, e y < δα := by linarith
  obtain ⟨-, hder⟩ := hmv (p := p) hb.le hbD (hu2.mono hbsub) hcd
    (fun y hy ↦ heq y (hrel (hbsub hy)).1 (hball2pos y (hbsub hy)))
    (fun y hy ↦ ⟨(hmaps y (hball2 (hbsub hy))).1,
      ball_subset_closedBall (hmaps y (hball2 (hbsub hy))).2⟩)
    (hint.mono_set (hbsub.trans hrel)) hsmall
  have hx'pos : 0 < x'.2 := hball2pos x' (mem_ball_self (by linarith))
  have hnhds : ball x' (2 * b) ∈ 𝓝 x' := isOpen_ball.mem_nhds (mem_ball_self (by linarith))
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u x' :=
    ((hu2.mdifferentiableOn (by norm_num)) x' (mem_ball_self (by linarith))).mdifferentiableAt
      hnhds
  have htrx := htr (p := p) (hbD hx'b) (hmaps x' (hball2 (mem_ball_self (by linarith)))).1
    (ball_subset_closedBall (hmaps x' (hball2 (mem_ball_self (by linarith)))).2) hmd
    (heq x' (hrel (mem_ball_self (by linarith))).1 hx'pos)
  have hHn : upperHalf ∈ 𝓝 x' :=
    mem_of_superset (isOpen_upperHalf_pos.mem_nhds hx'pos) fun y hy ↦ mem_upperHalf.2 (le_of_lt hy)
  rw [fderivWithin_of_mem_nhds hHn]
  set g := ‖fderiv ℝ (χ ∘ u) x' stdComplexLineReal‖ ^ 2
  have hIb : 0 ≤ ∫ y in ball x' b, e y := by
    have := setIntegral_le_relSquare (S := ∅) (empty_subset _) measurableSet_ball
      (hint.mono_set (hbsub.trans hrel)) fun y hy hy0 ↦ hf0 y ((hbsub.trans hrel) hy) hy0
    simpa using this
  have hstep : b ^ 2 * ‖fderiv ℝ (ι ∘ u) x'‖ ^ 2 ≤ (Aα * Cα + Bα) * (r ^ 2 + En) := by
    have h1 : b ^ 2 * ‖fderiv ℝ (ι ∘ u) x'‖ ^ 2 ≤ Aα * (b ^ 2 * g) + Bα * b ^ 2 := by
      have := mul_le_mul_of_nonneg_left htrx (sq_nonneg b)
      nlinarith
    have h2 : Aα * (b ^ 2 * g) ≤ Aα * Cα * (r ^ 2 + En) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (hder.trans ?_) hAα
      exact mul_le_mul_of_nonneg_left (by linarith) hCα
    nlinarith [mul_le_mul_of_nonneg_left hb2 hBα, mul_nonneg hBα hE0]
  have hab : a = 16 * b := by rw [hb_def]; ring
  calc a ^ 2 * ‖fderiv ℝ (ι ∘ u) x'‖ ^ 2 = 256 * (b ^ 2 * ‖fderiv ℝ (ι ∘ u) x'‖ ^ 2) := by
        rw [hab]; ring
    _ ≤ 256 * ((Aα * Cα + Bα) * (r ^ 2 + En)) := by gcongr
    _ = 256 * (Aα * Cα + Bα) * (r ^ 2 + En) := by ring

end Interior


section Edge

variable {E H M F H' N Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' (⊤ : ℕ∞) N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ω : SmoothTwoForm I M}

theorem dist_equivRealProdCLM_symm_edge (x' : ℝ × ℝ) (hx' : 0 ≤ x'.2) :
    dist (equivRealProdCLM.symm x') (equivRealProdCLM.symm (x'.1, (0 : ℝ))) = x'.2 := by
  rw [dist_eq_norm, equivRealProdCLM_symm_apply, equivRealProdCLM_symm_apply]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg hx']

/-- **Local bound near the edge** (McDuff–Salamon Lemma 4.3.1 (ii), §8.1, Remark 4.3.2). At a
point `n₀` of the Lagrangian and an edge point `ζ₀` there are a neighbourhood `O ∋ i n₀`, a radius
`ε` and constants such that for the members near `∞` and every relative ball `B_a(x') ∩ H` below
height `a/8`, inside a relative square `B_r(z₀) ∩ H ⊆ D` on which `u` solves the equation with
edge values on the Lagrangian, whose points lie within `ε` of `ζ₀` with values in `O`, and with
small energy, `a² ‖d(ι ∘ u)(x')‖² ≤ K (r² + E)`. -/
theorem exists_boundary_local_bound (hω : ω.IsNondegenerate) {ι : M → Y}
    (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hD : IsCompact D) (hDU : D ⊆ U) (hDH : D ⊆ upperHalf)
    (hdata : HalfChartDataConverge ω J Ks Kt U)
    (hJt : ∀ p, ∀ z ∈ D, ∀ x : M, (hω.symplecticFormAt x).Tames (J p z x))
    (hJb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, J p z x = J₀.almostComplexStructureAt x)
    (hKb : ∀ p, ∀ z ∈ U, z.2 = 0 → ∀ x, Ks p z x = 0)
    (n₀ : N) {ζ₀ : ℂ} (hζ₀ : equivRealProdCLM ζ₀ ∈ U) (hζ₀r : ζ₀.im = 0) :
    ∃ O : Set M, IsOpen O ∧ i n₀ ∈ O ∧ ∃ ε > 0, ∃ δ > 0, ∃ K ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z₀ x' : ℝ × ℝ⦄ ⦃r a : ℝ⦄,
      0 < a → a ≤ r → x' ∈ upperHalf → x'.2 < a / 8 →
      ball x' a ∩ upperHalf ⊆ ball z₀ r → ball z₀ r ∩ upperHalf ⊆ D →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J p y (u y)) (ω.perturbedMFDeriv (Ks p) (Kt p) u y).toLinearMap) →
      (∀ y ∈ ball z₀ r, y.2 = 0 → u y ∈ range i) →
      IntegrableOn (ω.floerEnergyDensity (Ks p) (Kt p) u) (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball x' a ∩ upperHalf, dist (equivRealProdCLM.symm y) ζ₀ < ε ∧ u y ∈ O) →
      r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y < δ →
      a ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf x'‖ ^ 2 ≤
        K * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (Ks p) (Kt p) u y) := by
  set χ := extChartAt I (i n₀) with hχ_def
  obtain ⟨O₀, hO₀, hn₀O₀, hO₀src, ε₀, hε₀, δ₀, hδ₀, C₀, hC₀, hev⟩ :=
    exists_local_chart_boundary_estimate hω hJ₀ hL hU hdata hJb hKb n₀ hζ₀ hζ₀r
  obtain ⟨ρ, hρ, hρK⟩ := exists_closedBall_subset_extChartAt_target (I := I) (i n₀)
  set Kb := closedBall (χ (i n₀)) ρ with hKb_def
  set O := O₀ ∩ (χ.source ∩ χ ⁻¹' ball (χ (i n₀)) ρ) with hO_def
  have hO : IsOpen O := hO₀.inter (isOpen_extChartAt_preimage' _ isOpen_ball)
  have hn₀O : i n₀ ∈ O := ⟨hn₀O₀, mem_extChartAt_source _, mem_ball_self hρ⟩
  obtain ⟨Ĵ, Xs, Xt, hĴ, hXs, hXt, hĴc, hXsc, hXtc, hagree⟩ := hdata (i n₀)
  have hW : IsOpen (U ×ˢ χ.target) := hU.prod (isOpen_extChartAt_target (i n₀))
  have hDKW : D ×ˢ Kb ⊆ U ×ˢ χ.target := prod_mono hDU hρK
  have hagD : ∀ p, ∀ q ∈ D ×ˢ Kb, Ĵ p q = Floer.almostComplexInChartAt I (i n₀) (J p) q ∧
      Xs p q = ω.hamiltonianVectorFieldInChartAt (i n₀) (Ks p) q ∧
      Xt p q = ω.hamiltonianVectorFieldInChartAt (i n₀) (Kt p) q := fun p q hq ↦
    hagree p q ⟨⟨hDU hq.1, hDH hq.1⟩, hρK hq.2⟩
  have hcJ (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ Kb) : ContDiffAt ℝ 2 (Ĵ p) q :=
    (hĴ p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hcXs (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ Kb) : ContDiffAt ℝ 3 (Xs p) q :=
    (hXs p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hcXt (p : OnePoint ℕ) (q : (ℝ × ℝ) × E) (hq : q ∈ D ×ˢ Kb) : ContDiffAt ℝ 3 (Xt p) q :=
    (hXt p).contDiffAt (hW.mem_nhds (hDKW hq))
  have hĴcont := continuousOn_onePoint_apply hcJ fun q hq ↦ hĴc q (hDKW hq)
  have hXscont := continuousOn_onePoint_apply hcXs fun q hq ↦ hXsc q (hDKW hq)
  have hXtcont := continuousOn_onePoint_apply hcXt fun q hq ↦ hXtc q (hDKW hq)
  have hJcont : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      Floer.almostComplexInChartAt I (i n₀) (J q.1) q.2) (univ ×ˢ (D ×ˢ Kb)) :=
    hĴcont.congr fun q hq ↦ ((hagD q.1 q.2 hq.2).1).symm
  have hXcont : ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      ω.hamiltonianVectorFieldInChartAt (i n₀) (Ks q.1) q.2) (univ ×ˢ (D ×ˢ Kb)) :=
    hXscont.congr fun q hq ↦ ((hagD q.1 q.2 hq.2).2.1).symm
  obtain ⟨A₁, hA₁, B₁, hB₁, hcomp⟩ := exists_uniform_norm_fderiv_extChartAt_comp_sq_le hω (i n₀)
    hD (isCompact_closedBall _ _) hρK hJcont hXcont (fun p z hz y _ ↦ hJt p z hz _)
  obtain ⟨A₂, hA₂, B₂, hB₂, htr⟩ := exists_uniform_norm_fderivWithin_comp_sq_le_chart hι (i n₀)
    hD (isCompact_closedBall _ _) hρK hĴcont hXscont hXtcont
  set κ := (1 + B₁) * π + A₁ + 1 with hκ_def
  have hκ : 0 < κ := by positivity
  refine ⟨O, hO, hn₀O, ε₀, hε₀, δ₀ / κ, div_pos hδ₀ hκ, 16 * (A₂ * C₀ * κ / π + B₂),
    by positivity, ?_⟩
  filter_upwards [hev] with p hp
  intro u z₀ x' r a ha har hx'H hx'2 hsub hrD hu heq hbd hint hloc hE
  set e := ω.floerEnergyDensity (Ks p) (Kt p) u with he_def
  set En := ∫ y in ball z₀ r ∩ upperHalf, e y with hEn_def
  set L : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM with hL_def
  set H₀ : Set ℂ := {y : ℂ | 0 ≤ y.im} with hH₀_def
  have hHpre : H₀ = L ⁻¹' upperHalf := preimage_upperHalf_equivRealProdCLM.symm
  have hx'2' : 0 ≤ x'.2 := mem_upperHalf.1 hx'H
  set x'' : ℝ × ℝ := (x'.1, 0) with hx''_def
  set ζ : ℂ := L.symm x'' with hζ_def
  set z : ℂ := L.symm x' with hz_def
  have hζim : ζ.im = 0 := by simp [hζ_def, hL_def, equivRealProdCLM_symm_apply, x'']
  have hzim : z.im = x'.2 := by simp [hz_def, hL_def, equivRealProdCLM_symm_apply]
  have hdzζ : dist z ζ = x'.2 := dist_equivRealProdCLM_symm_edge x' hx'2'
  have hLz : L z = x' := L.apply_symm_apply x'
  -- The half-disc of radius `5a/8` about `ζ` lies over `B_a(x') ∩ H`.
  have hhalf : ∀ y ∈ H₀ ∩ ball ζ (5 * a / 8), L y ∈ ball x' a ∩ upperHalf := by
    intro y hy
    refine ⟨mem_ball.2 ?_, ?_⟩
    · have h1 := dist_equivRealProdCLM_le y x'
      have h2 := dist_triangle y ζ z
      have h3 := mem_ball.1 hy.2
      rw [dist_comm ζ z, hdzζ] at h2
      change dist (L y) x' ≤ dist y z at h1
      linarith
    · rw [hHpre] at hy; exact hy.1
  set V : Set (ℝ × ℝ) := L.symm ⁻¹' ball ζ (5 * a / 8) with hV_def
  have hV : IsOpen V := isOpen_ball.preimage L.symm.continuous
  have hVH : ∀ y ∈ V ∩ upperHalf, L.symm y ∈ H₀ ∩ ball ζ (5 * a / 8) := by
    intro y hy
    refine ⟨?_, hy.1⟩
    rw [hHpre, mem_preimage, L.apply_symm_apply]; exact hy.2
  have hVsub : V ∩ upperHalf ⊆ ball x' a ∩ upperHalf := fun y hy ↦ by
    have := hhalf _ (hVH y hy)
    rwa [L.apply_symm_apply] at this
  have hVrel : V ∩ upperHalf ⊆ ball z₀ r ∩ upperHalf := fun y hy ↦
    ⟨hsub (hVsub hy), (hVsub hy).2⟩
  have hmapsV : MapsTo u (V ∩ upperHalf) χ.source := fun y hy ↦ (hloc y (hVsub hy)).2.2.1
  obtain ⟨hv, hceq⟩ := chartEquation_within (form := ω) (i n₀) (Ĵ := Ĵ p) (Xs := Xs p)
    (Xt := Xt p) (U := U) (hĴ p).continuousOn (hXs p).continuousOn (hXt p).continuousOn
    (hagree p) hV (hVrel.trans (hrD.trans hDU)) (hu.mono hVrel) hmapsV
    (fun y hy hy2 ↦ heq y (hVrel ⟨hy, mem_upperHalf.2 hy2.le⟩).1 hy2)
  have hmapsL : MapsTo L (H₀ ∩ ball ζ (5 * a / 8)) (V ∩ upperHalf) := by
    intro y hy
    refine ⟨?_, (hhalf y hy).2⟩
    rw [hV_def, mem_preimage, L.symm_apply_apply]; exact hy.2
  have hw : ContDiffOn ℝ 3 (χ ∘ u ∘ L) (H₀ ∩ ball ζ (5 * a / 8)) :=
    hv.comp L.contDiff.contDiffOn hmapsL
  have hfdw : ∀ y ∈ H₀ ∩ ball ζ (5 * a / 8), ∀ v,
      fderivWithin ℝ (χ ∘ u ∘ L) H₀ y v = fderivWithin ℝ (χ ∘ u) upperHalf (L y) (L v) := by
    intro y hy v
    have h := L.comp_right_fderivWithin (f := χ ∘ u) (s := upperHalf) (x := y)
      (by rw [← hHpre]; exact uniqueDiffOn_setOfPred_le_im 0 y hy.1)
    rw [← hHpre] at h
    rw [show χ ∘ u ∘ L = (χ ∘ u) ∘ L from rfl, h]
    rfl
  have hf0 := floerEnergyDensity_nonneg_relSquare hω (hJt p) hrD heq
  have hmeas : MeasurableSet (ball z₀ r ∩ upperHalf) :=
    measurableSet_ball.inter (isClosed_le continuous_const continuous_snd).measurableSet
  have hE0 : 0 ≤ En := by
    have := setIntegral_le_relSquare (S := ∅) (empty_subset _) hmeas hint hf0
    simpa using this
  -- The graph energy of the coordinate expression on the half-disc of radius `a/2`.
  have hgraph : ∫ y in H₀ ∩ ball ζ (a / 2), (1 + ‖fderivWithin ℝ (χ ∘ u ∘ L) H₀ y 1‖ ^ 2) ≤
      κ * (r ^ 2 + En) := by
    have hsubh : ∀ y ∈ H₀ ∩ ball ζ (a / 2), y ∈ H₀ ∩ ball ζ (5 * a / 8) := fun y hy ↦
      ⟨hy.1, ball_subset_ball (by linarith) hy.2⟩
    have h := setIntegral_halfDisc_le (T := ball z₀ r ∩ upperHalf) (f := e)
      (g := fun y ↦ 1 + ‖fderivWithin ℝ (χ ∘ u ∘ L) H₀ y 1‖ ^ 2) (ζ := ζ) (r := a / 2)
      (A := A₁) (B := 1 + B₁) (by positivity) hA₁ (by positivity) hmeas
      (fun y hy ↦ hVrel (hmapsL (hsubh y hy))) hint hf0
      (integrableOn_one_add_sq_halfDisc (by linarith) (hw.of_le (by norm_num)))
      (fun y hy hy0 ↦ by
        have hyL := hmapsL (hsubh y hy)
        have hyrel := hVrel hyL
        have hLy2 : 0 < (L y).2 := by simpa [hL_def] using hy0
        have hnhds : ball z₀ r ∩ upperHalf ∈ 𝓝 (L y) := inter_mem (isOpen_ball.mem_nhds hyrel.1)
          (mem_of_superset (isOpen_upperHalf_pos.mem_nhds hLy2) fun z hz ↦
            mem_upperHalf.2 (le_of_lt hz))
        have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (L y) :=
          ((hu.mdifferentiableOn (by norm_num)) _ hyrel).mdifferentiableAt hnhds
        have hHn : upperHalf ∈ 𝓝 (L y) := mem_of_superset (isOpen_upperHalf_pos.mem_nhds hLy2)
          fun z hz ↦ mem_upperHalf.2 (le_of_lt hz)
        have hc := hcomp (p := p) (hrD hyrel) (hmapsV hyL)
          (ball_subset_closedBall (hloc _ (hVsub hyL)).2.2.2) hmd (heq _ hyrel.1 hLy2)
        rw [hfdw y (hsubh y hy), equivRealProdCLM_one, fderivWithin_of_mem_nhds hHn]
        linarith)
    calc ∫ y in H₀ ∩ ball ζ (a / 2), (1 + ‖fderivWithin ℝ (χ ∘ u ∘ L) H₀ y 1‖ ^ 2)
        ≤ (1 + B₁) * (π * (a / 2) ^ 2) + A₁ * En := h
      _ ≤ κ * (r ^ 2 + En) := by
        have ha2 : (a / 2) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        have hπ : 0 < π := pi_pos
        nlinarith [mul_le_mul_of_nonneg_left ha2 (by positivity : (0 : ℝ) ≤ (1 + B₁) * π),
          mul_nonneg hA₁ hE0, mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + B₁) * π + 1) hE0,
          sq_nonneg r]
  have hgraphδ : ∫ y in H₀ ∩ ball ζ (a / 2), (1 + ‖fderivWithin ℝ (χ ∘ u ∘ L) H₀ y 1‖ ^ 2) <
      δ₀ := by
    refine hgraph.trans_lt ?_
    rw [lt_div_iff₀ hκ] at hE
    linarith
  -- The edge estimate on the half-disc.
  have hballs : ball z (a / 4) ⊆ ball ζ (a / 2) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have := dist_triangle y z ζ
    rw [hdzζ] at this
    linarith
  have hmain := hp (u := u) (c := z₀) (s := r) (x := ζ) (z := z) (r := a / 2) (R := 5 * a / 8)
    (ρ := a / 4) hζim (by rw [hzim]; exact hx'2') (by positivity) (by linarith) hballs
    (hrD.trans hDU) hu heq hbd
    (fun y hy ↦ by
      have h := hloc _ (hhalf y hy)
      rw [L.symm_apply_apply] at h
      exact ⟨hsub (hhalf y hy), h.1, h.2.1⟩) hgraphδ
  -- Back to the ambient derivative at `x'`.
  have hzh : z ∈ H₀ ∩ ball ζ (5 * a / 8) :=
    ⟨by simp [hH₀_def, hzim, hx'2'], mem_ball.2 (by rw [hdzζ]; linarith)⟩
  have hx'V : x' ∈ V ∩ upperHalf := by
    have := hmapsL hzh; rwa [hLz] at this
  have hdiff : DifferentiableWithinAt ℝ (χ ∘ u) upperHalf x' := by
    have h := (hv.differentiableOn (by norm_num)) x' hx'V
    rw [inter_comm] at h
    exact (differentiableWithinAt_inter (hV.mem_nhds hx'V.1)).1 h
  have htrx := htr (p := p) (u := u) (V := V) (y := x') hV hx'V (hrD (hVrel hx'V))
    hmapsV (ball_subset_closedBall (hloc _ (hVsub hx'V)).2.2.2) hdiff (hceq x' hx'V)
  have hrel1 : fderivWithin ℝ (χ ∘ u ∘ L) H₀ z 1 =
      fderivWithin ℝ (χ ∘ u) upperHalf x' stdComplexLineReal := by
    rw [hfdw z hzh, equivRealProdCLM_one, hLz]
  set g := ‖fderivWithin ℝ (χ ∘ u) upperHalf x' stdComplexLineReal‖ ^ 2
  rw [hrel1] at hmain
  have hπ : 0 < π := pi_pos
  have hI0 : 0 ≤ ∫ y in H₀ ∩ ball ζ (a / 2), (1 + ‖fderivWithin ℝ (χ ∘ u ∘ L) H₀ y 1‖ ^ 2) :=
    setIntegral_nonneg ((isClosed_le continuous_const continuous_im).measurableSet.inter
      measurableSet_ball) fun y _ ↦ by positivity
  have hstep : (a / 4) ^ 2 * (1 + g) ≤ C₀ * κ / π * (r ^ 2 + En) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    nlinarith [mul_le_mul_of_nonneg_left hgraph hC₀]
  have ha4 : (a / 4) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hfinal : (a / 4) ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf x'‖ ^ 2 ≤
      (A₂ * C₀ * κ / π + B₂) * (r ^ 2 + En) := by
    have h1 : (a / 4) ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf x'‖ ^ 2 ≤
        A₂ * ((a / 4) ^ 2 * (1 + g)) + B₂ * (a / 4) ^ 2 := by
      have := mul_le_mul_of_nonneg_left htrx (sq_nonneg (a / 4))
      nlinarith [mul_nonneg hA₂ (sq_nonneg (a / 4))]
    have h2 : A₂ * ((a / 4) ^ 2 * (1 + g)) ≤ A₂ * (C₀ * κ / π * (r ^ 2 + En)) :=
      mul_le_mul_of_nonneg_left hstep hA₂
    have h3 : A₂ * (C₀ * κ / π * (r ^ 2 + En)) = A₂ * C₀ * κ / π * (r ^ 2 + En) := by ring
    nlinarith [mul_le_mul_of_nonneg_left ha4 hB₂, mul_nonneg hB₂ hE0]
  calc a ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf x'‖ ^ 2 =
      16 * ((a / 4) ^ 2 * ‖fderivWithin ℝ (ι ∘ u) upperHalf x'‖ ^ 2) := by ring
    _ ≤ 16 * ((A₂ * C₀ * κ / π + B₂) * (r ^ 2 + En)) :=
        mul_le_mul_of_nonneg_left hfinal (by norm_num)
    _ = 16 * (A₂ * C₀ * κ / π + B₂) * (r ^ 2 + En) := by ring

end Edge

end JainFirst.Unconditional.Extraction.SmallEnergy
