module

public import JainFirst.Unconditional.NativeStripConvergence.HalfPlane
import all JainFirst.Floer.GeometricCounts
import all JainFirst.StripCompactnessRescaling

/-!
# Native strip convergence, G3: centres of the levels and strip-level convergence

Blueprint action `collar-coverage--native-strip-convergence`.

From the gauge data `ChainGauges` of native convergence to a chain of unary levels:

* `natural_ends`: the external ends are the natural ones (level `0` at the output, level `N` at
  the input), when `a ≠ b` (the side clause excludes the swap: `not_far_zero`) or the two end
  chords differ (the end clause forces it);
* `level_punctures`: then both punctures converge under the inverse gauges at every level (the
  collapse clauses propagate them along the chain);
* `level_nearIdentity`: each gauge is a strip translation by `c m` followed by a Möbius map
  converging to the identity (`exists_nearIdentity`);
* `level_tendstoUniformlyOn`: on a compact manifold with `TwoPointCharts`, the translated maps
  converge to the level uniformly on compact subsets of the closed strip;
* `tendsto_centre_sub`: consecutive centres separate;
* `exists_centres`: **(T1)** the centres, separation, level convergence, energy and class.
-/

@[expose] public noncomputable section

open Filter Function Matrix Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Unconditional.Extraction
open JainFirst.NativeInterface.V2 JainFirst.StripCompactness
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O} {N : ℕ} {y : Fin (N + 2) → D.Generators a b} {v : ChainLevels D y}
  {u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0)}
  {r : Fin (N + 1) → ℕ → SphereAutomorphism}

/-! ### The near-translation decomposition at each level -/

/-- **Near-translation decomposition of the gauge of a level**, given the convergence of both
punctures under the inverse gauge. -/
theorem level_nearIdentity (hG : ChainGauges (I := I) y v u r) (i : Fin (N + 1))
    (hp0 : Tendsto (fun m ↦ (r i m).symm ((u m).val.1.puncture 0 : OnePoint ℂ)) atTop
      (𝓝 ((v i).val.1.puncture 0 : OnePoint ℂ)))
    (hp1 : Tendsto (fun m ↦ (r i m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
      (𝓝 ((v i).val.1.puncture 1 : OnePoint ℂ))) :
    ∃ c p q : ℕ → ℝ, Tendsto p atTop (𝓝 0) ∧ Tendsto q atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ w : ℂ,
        ((levelMatrix (u m).val.1 (v i).val.1 (r i m))⁻¹ * shiftGL (c m)) • (w : OnePoint ℂ) =
          if (q m : ℂ) * w + 1 = 0 then OnePoint.infty else
            (((w + p m) / (q m * w + 1) : ℂ) : OnePoint ℂ) := by
  have hp₁ : ((0 : ℝ), (1 : ℝ)) ∈ closedStrip := by
    change (1 : ℝ) ∈ Icc (0 : ℝ) 1; exact ⟨zero_le_one, le_rfl⟩
  have hp₂ : ((0 : ℝ), (0 : ℝ)) ∈ closedStrip := by
    change (0 : ℝ) ∈ Icc (0 : ℝ) 1; exact ⟨le_rfl, zero_le_one⟩
  have hp₃ : ((1 : ℝ), (1 : ℝ)) ∈ closedStrip := by
    change (1 : ℝ) ∈ Icc (0 : ℝ) 1; exact ⟨zero_le_one, le_rfl⟩
  have e₁ := eventually_side_value hG i 0 hp₁ (unaryFullStripChart_sides (v i).val.1 0).2
  have e₂ := eventually_side_value hG i 1 hp₂ (unaryFullStripChart_sides (v i).val.1 0).1
  have e₃ := eventually_side_value hG i 0 hp₃ (unaryFullStripChart_sides (v i).val.1 1).2
  have hexp : Real.exp (-Real.pi * 1) < 1 := by
    have h : Real.exp (-Real.pi * 1) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  refine exists_nearIdentity (fun m ↦ levelMatrix (u m).val.1 (v i).val.1 (r i m))
    (x₁ := 1) (x₂ := -1) (x₃ := Real.exp (-Real.pi * 1)) (by norm_num) hexp.ne'
    (by linarith [Real.exp_pos (-Real.pi * 1)]) ?_ (eventually_interior_value hG i)
    (tendsto_levelMatrix_inv_zero hp1) (tendsto_levelMatrix_inv_infty hp0)
  filter_upwards [e₁, e₂, e₃] with m hm₁ hm₂ hm₃
  obtain ⟨_, x₁, _, h₁, _⟩ := hm₁
  obtain ⟨_, x₂, _, h₂, _⟩ := hm₂
  obtain ⟨_, x₃, _, h₃, _⟩ := hm₃
  refine ⟨⟨x₁, ?_⟩, ⟨x₂, ?_⟩, ⟨x₃, ?_⟩⟩
  · rw [← h₁, stripExp_zero_one, Complex.ofReal_one]
  · rw [← h₂, stripExp_zero_zero, Complex.ofReal_neg, Complex.ofReal_one]
  · rw [← h₃, stripExp_one]

/-! ### Uniform convergence of the translated maps -/

omit [IsManifold I ∞ M] in
/-- The `k = 0` chart clause of `AllChartMapConverges`, read at the identity chart. -/
theorem allChart_zero {f : ℕ → ℂ → M} {g : ℂ → M} {ρ : ℕ → SphereAutomorphism} {A : Set ℂ}
    (h : AllChartMapConverges (I := I) (fun m w ↦ w.elim (f m 0) (f m)) (fun w ↦ w.elim (g 0) g)
      ρ ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' A))
    (K : Set ℂ) (hKA : K ⊆ A) (hK : IsCompact K) (y : M)
    (hy : ∀ w ∈ K, g w ∈ (extChartAt I y).source) :
    TendstoUniformlyOn (fun m (w : ℂ) ↦ extChartAt I y (f m ((ρ m (w : OnePoint ℂ)).elim 0 id)))
      (fun w ↦ extChartAt I y (g w)) atTop K := by
  have h0 := h (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) K hK (fun w hw ↦ ⟨w, hKA hw, rfl⟩) y
    (fun w hw ↦ hy w hw) 0
  dsimp only at h0
  have h1 := (continuousMultilinearCurryFin0 ℝ ℂ E).isometry.uniformContinuous.comp_tendstoUniformlyOn h0
  have helim : ∀ (F : ℂ → M) (x : OnePoint ℂ), x.elim (F 0) F = F (x.elim 0 id) := by
    intro F x
    cases x <;> rfl
  refine (h1.congr (Eventually.of_forall fun m w _ ↦ ?_)).congr_right fun w _ ↦ ?_
  · simp only [Function.comp_apply, iteratedFDerivWithin_zero_eq_comp,
      LinearIsometryEquiv.apply_symm_apply, Diffeomorph.coe_refl, id, helim]
  · simp only [Function.comp_apply, iteratedFDerivWithin_zero_eq_comp,
      LinearIsometryEquiv.apply_symm_apply, Diffeomorph.coe_refl, id]
    rfl

/-- **Uniform convergence of a level in strip coordinates.** Given the near-translation
decomposition of its gauge, on a compact manifold with `TwoPointCharts` the maps of the sequence,
translated by the centres `c m`, converge to the level uniformly on every compact subset of the
closed strip. -/
theorem level_tendstoUniformlyOn [CompactSpace M] (hTP : TwoPointCharts I M)
    (hG : ChainGauges (I := I) y v u r) (i : Fin (N + 1)) {c p q : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hF : ∀ᶠ m in atTop, ∀ w : ℂ,
      ((levelMatrix (u m).val.1 (v i).val.1 (r i m))⁻¹ * shiftGL (c m)) • (w : OnePoint ℂ) =
        if (q m : ℂ) * w + 1 = 0 then OnePoint.infty else
          (((w + p m) / (q m * w + 1) : ℂ) : OnePoint ℂ))
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ complexStrip) :
    TendstoUniformlyOn (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
      (levelStripMap (v i).val.2.solution.toFun (v i).val.1 0) atTop K := by
  set d' := (v i).val.1
  set sol₀ := (v i).val.2.solution.toFun
  set G : ℕ → ℂ → M := fun m ζ ↦ (u m).val.2.solution.toFun ((r i m (ζ : OnePoint ℂ)).elim 0 id)
  -- (1) uniform convergence of the gauged maps on compact subsets of the punctured disc
  have hsol₀ : ContinuousOn sol₀ d'.surface := (v i).val.2.solution.smooth.continuousOn
  have hC0 : ∀ K' ⊆ d'.surface, IsCompact K' → TendstoUniformlyOn G sol₀ atTop K' :=
    fun K' hK'A hK'c ↦ tendstoUniformlyOn_of_chartwise hTP hsol₀
      (fun K'' hK''A hK''c y' hy' ↦ allChart_zero (hG.map i) K'' hK''A hK''c y' hy') hK'c hK'A
  -- (2) the compact set of half-plane points
  set e : ℂ → ℂ := fun z ↦ stripExp z.re z.im
  have he : Continuous e := continuous_stripExp_complex
  set S := e '' K
  have hSc : IsCompact S := hK.image he
  have hS0 : (0 : ℂ) ∉ S := by
    rintro ⟨z, -, hz⟩
    exact stripExp_ne_zero _ _ hz
  have hSim : ∀ w ∈ S, 0 ≤ w.im := by
    rintro _ ⟨z, hz, rfl⟩
    exact stripExp_im_nonneg (show z.im ∈ Icc (0 : ℝ) 1 from hKS hz)
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hSc.isClosed.isOpen_compl 0 hS0
  set δ := ρ / 2 with hδdef
  have hδ : 0 < δ := half_pos hρ
  set C := {w : ℂ | 0 ≤ w.im} ∩ cthickening δ S
  have hCc : IsCompact C :=
    (hSc.cthickening (r := δ)).inter_left (isClosed_le continuous_const Complex.continuous_im)
  have hC0' : ∀ w ∈ C, w ≠ 0 := by
    rintro w ⟨-, hw⟩ rfl
    rw [hSc.cthickening_eq_biUnion_closedBall hδ.le] at hw
    obtain ⟨x, hx, hx0⟩ := mem_iUnion₂.1 hw
    rw [mem_closedBall, dist_comm] at hx0
    exact hρS (mem_ball.2 (by linarith)) hx
  have hSC : S ⊆ C := fun w hw ↦ ⟨hSim w hw, self_subset_cthickening S hw⟩
  -- (3) the reparametrized maps on the half-plane
  set Φ := upperRead d'
  have hΦC : ContinuousOn Φ C := (continuousOn_upperRead d').mono fun w hw ↦ hw.1
  have hΦsurf : MapsTo Φ C d'.surface := fun w hw ↦ upperRead_mem_surface d' hw.1 (hC0' w hw)
  have hH : TendstoUniformlyOn (fun m ↦ G m ∘ Φ) (sol₀ ∘ Φ) atTop C :=
    ((hC0 (Φ '' C) (image_subset_iff.2 hΦsurf) (hCc.image_of_continuousOn hΦC)).comp Φ).mono
      (subset_preimage_image Φ C)
  have hH₀ : ContinuousOn (sol₀ ∘ Φ) C := hsol₀.comp hΦC hΦsurf
  -- (4) the near-identity maps
  set φ : ℕ → ℂ → ℂ := fun m w ↦ (w + p m) / ((q m : ℂ) * w + 1)
  obtain ⟨hpole, hφ⟩ := tendstoUniformlyOn_nearId hp hq hSc.isBounded
  have hpq : ∀ᶠ m in atTop, p m * q m ≤ 1 := by
    have : Tendsto (fun m ↦ p m * q m) atTop (𝓝 0) := by simpa using hp.mul hq
    exact this.eventually (ge_mem_nhds one_pos)
  have hφC : ∀ᶠ m in atTop, MapsTo (φ m) S C := by
    filter_upwards [hpq, Metric.tendstoUniformlyOn_iff.1 hφ δ hδ] with m hm hmδ w hw
    refine ⟨nearId_im_nonneg hm (hSim w hw), ?_⟩
    exact mem_cthickening_of_dist_le _ w δ S hw (by rw [dist_comm]; exact (hmδ w hw).le)
  have htrans := (tendstoUniformlyOn_comp_near hCc hH hH₀ hSC hφC hφ).comp e
  -- (5) identification with the translated maps
  refine (htrans.mono (subset_preimage_image e K)).congr ?_ |>.congr_right ?_
  · filter_upwards [hF, hpole, hpq] with m hm hmpole hmpq z hz
    have hzS : e z ∈ S := mem_image_of_mem e hz
    have hz' : (z.re, z.im) ∈ closedStrip := show z.im ∈ Icc (0 : ℝ) 1 from hKS hz
    have hz'' : (z.re + c m, z.im) ∈ closedStrip := show z.im ∈ Icc (0 : ℝ) 1 from hKS hz
    have hφz : ((levelMatrix (u m).val.1 d' (r i m))⁻¹ * shiftGL (c m)) • (e z : OnePoint ℂ) =
        (φ m (e z) : OnePoint ℂ) := by
      rw [hm, ite_eq_right (hmpole _ hzS)]
    have hφim : 0 ≤ (φ m (e z)).im := nearId_im_nonneg hmpq (hSim _ hzS)
    have hval : r i m ((Φ (φ m (e z)) : ℂ) : OnePoint ℂ) =
        (unaryFullStripChart (u m).val.1 (z.re + c m, z.im) : OnePoint ℂ) := by
      rw [← upperGL_smul_coe_of_im_nonneg d' hφim, ← hφz, gaugeGL_apply, ← mul_smul, ← mul_smul,
        ← upperGL_smul_stripExp _ hz'', stripExp_add, ← shiftGL_smul_coe, ← mul_smul]
      congr 1
      simp only [levelMatrix]
      group
    simp only [Function.comp_apply, levelStripMap, G]
    rw [hval]
    rfl
  · intro z hz
    simp only [Function.comp_apply, levelStripMap, add_zero]
    exact congrArg sol₀ (upperRead_stripExp d' (p := (z.re, z.im)) (show z.im ∈ Icc (0 : ℝ) 1 from hKS hz))

/-! ### Separation of consecutive centres -/

/-- **Consecutive centres separate**, from the collapse of the relative gauges across a break. -/
theorem tendsto_centre_sub (hG : ChainGauges (I := I) y v u r) (k : Fin N)
    {c₁ p₁ q₁ c₂ p₂ q₂ : ℕ → ℝ}
    (hp₁ : Tendsto p₁ atTop (𝓝 0)) (hq₁ : Tendsto q₁ atTop (𝓝 0))
    (hF₁ : ∀ᶠ m in atTop, ∀ w : ℂ,
      ((levelMatrix (u m).val.1 (v k.castSucc).val.1 (r k.castSucc m))⁻¹ * shiftGL (c₁ m)) •
        (w : OnePoint ℂ) = if (q₁ m : ℂ) * w + 1 = 0 then OnePoint.infty else
          (((w + p₁ m) / (q₁ m * w + 1) : ℂ) : OnePoint ℂ))
    (hp₂ : Tendsto p₂ atTop (𝓝 0)) (hq₂ : Tendsto q₂ atTop (𝓝 0))
    (hF₂ : ∀ᶠ m in atTop, ∀ w : ℂ,
      ((levelMatrix (u m).val.1 (v k.succ).val.1 (r k.succ m))⁻¹ * shiftGL (c₂ m)) •
        (w : OnePoint ℂ) = if (q₂ m : ℂ) * w + 1 = 0 then OnePoint.infty else
          (((w + p₂ m) / (q₂ m * w + 1) : ℂ) : OnePoint ℂ)) :
    Tendsto (fun m ↦ c₂ m - c₁ m) atTop atTop := by
  set d₁ := (v k.castSucc).val.1
  set d₂ := (v k.succ).val.1
  set h₁ := fun m ↦ levelMatrix (u m).val.1 d₁ (r k.castSucc m)
  set h₂ := fun m ↦ levelMatrix (u m).val.1 d₂ (r k.succ m)
  set F₁ := fun m ↦ (h₁ m)⁻¹ * shiftGL (c₁ m)
  set F₂ := fun m ↦ (h₂ m)⁻¹ * shiftGL (c₂ m)
  -- the test points `U₂ • F₂ • 1`
  set a₂ : ℕ → ℂ := fun m ↦ (1 + p₂ m) / (q₂ m * 1 + 1)
  have ha₂ : Tendsto a₂ atTop (𝓝 1) := by
    have hA : Tendsto (fun m ↦ (1 : ℂ) + p₂ m) atTop (𝓝 (1 + ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.add hp₂.ofReal
    have hB : Tendsto (fun m ↦ (q₂ m : ℂ) * 1 + 1) atTop (𝓝 (((0 : ℝ) : ℂ) * 1 + 1)) :=
      (hq₂.ofReal.mul_const 1).add_const 1
    have h := hA.div hB (by norm_num)
    rw [show ((1 : ℂ) + ((0 : ℝ) : ℂ)) / (((0 : ℝ) : ℂ) * 1 + 1) = 1 by norm_num] at h
    exact h
  have hF₂1 : ∀ᶠ m in atTop, F₂ m • ((1 : ℂ) : OnePoint ℂ) = ((a₂ m : ℂ) : OnePoint ℂ) := by
    have hne : ∀ᶠ m in atTop, (q₂ m : ℂ) * 1 + 1 ≠ 0 := by
      have : Tendsto (fun m ↦ (q₂ m : ℂ) * 1 + 1) atTop (𝓝 (((0 : ℝ) : ℂ) * 1 + 1)) :=
        (hq₂.ofReal.mul_const 1).add_const 1
      exact this.eventually_ne (by norm_num)
    filter_upwards [hF₂, hne] with m hm hne
    rw [hm, ite_eq_right hne]
  set x : ℕ → OnePoint ℂ := fun m ↦ upperGL d₂ • F₂ m • ((1 : ℂ) : OnePoint ℂ)
  have hx : Tendsto x atTop (𝓝 (upperGL d₂ • ((1 : ℂ) : OnePoint ℂ))) := by
    have h1 : Tendsto (fun m ↦ ((a₂ m : ℂ) : OnePoint ℂ)) atTop (𝓝 ((1 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto _).comp ha₂
    have h2 := ((continuous_gl_smul (upperGL d₂)).tendsto _).comp h1
    refine h2.congr' ?_
    filter_upwards [hF₂1] with m hm
    simp only [Function.comp_apply, x, hm]
  have hx0 : upperGL d₂ • ((1 : ℂ) : OnePoint ℂ) ≠ (d₂.puncture 0 : OnePoint ℂ) := by
    rw [← upperGL_smul_infty d₂]
    exact fun h ↦ OnePoint.coe_ne_infty _ (smul_left_cancel _ h)
  have hcol := tendsto_of_collapses (hG.collapseDown k) hx hx0
  -- in half-plane coordinates: `F₁ • shiftGL (c₂ - c₁) • 1 → 0`
  have hrel : ∀ m, (r k.castSucc m).symm (r k.succ m (x m)) =
      upperGL d₁ • F₁ m • shiftGL (c₂ m - c₁ m) • ((1 : ℂ) : OnePoint ℂ) := by
    intro m
    rw [gaugeGL_symm_apply, gaugeGL_apply]
    simp only [x, ← mul_smul, F₁, F₂, h₁, h₂, levelMatrix]
    congr 1
    rw [← shiftGL_inv_mul]
    group
  have hzero : Tendsto (fun m ↦ F₁ m • shiftGL (c₂ m - c₁ m) • ((1 : ℂ) : OnePoint ℂ)) atTop
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    have h := ((continuous_gl_smul (upperGL d₁)⁻¹).tendsto _).comp (hcol.congr hrel)
    rw [← upperGL_smul_zero d₁, inv_smul_smul] at h
    refine h.congr fun m ↦ ?_
    simp only [Function.comp_apply, inv_smul_smul]
  -- the scaling factor
  set t : ℕ → ℂ := fun m ↦ ((Real.exp (-Real.pi * (c₂ m - c₁ m)) : ℝ) : ℂ)
  have hst : ∀ m, shiftGL (c₂ m - c₁ m) • ((1 : ℂ) : OnePoint ℂ) = ((t m : ℂ) : OnePoint ℂ) := by
    intro m
    rw [shiftGL_smul_coe, mul_one]
  have hfin : ∀ᶠ m in atTop,
      F₁ m • shiftGL (c₂ m - c₁ m) • ((1 : ℂ) : OnePoint ℂ) ≠ OnePoint.infty :=
    hzero (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty 0))
  set b₁ : ℕ → ℂ := fun m ↦ (t m + p₁ m) / (q₁ m * t m + 1)
  have hb : ∀ᶠ m in atTop, (q₁ m : ℂ) * t m + 1 ≠ 0 ∧
      F₁ m • shiftGL (c₂ m - c₁ m) • ((1 : ℂ) : OnePoint ℂ) = ((b₁ m : ℂ) : OnePoint ℂ) := by
    filter_upwards [hF₁, hfin] with m hm hf
    rw [hst, hm] at hf ⊢
    have hne : (q₁ m : ℂ) * t m + 1 ≠ 0 := fun h0 ↦ hf (by rw [ite_eq_left h0])
    exact ⟨hne, by rw [ite_eq_right hne]⟩
  have hb0 : Tendsto b₁ atTop (𝓝 0) :=
    tendsto_of_coe (hzero.congr' (hb.mono fun m hm ↦ hm.2))
  have ht : ∀ᶠ m in atTop, t m = (b₁ m - p₁ m) / (1 - q₁ m * b₁ m) := by
    have hden : ∀ᶠ m in atTop, (1 : ℂ) - q₁ m * b₁ m ≠ 0 := by
      have : Tendsto (fun m ↦ (1 : ℂ) - q₁ m * b₁ m) atTop (𝓝 (1 - ((0 : ℝ) : ℂ) * 0)) :=
        tendsto_const_nhds.sub (hq₁.ofReal.mul hb0)
      exact this.eventually_ne (by norm_num)
    filter_upwards [hb, hden] with m hm hd
    rw [eq_div_iff hd]
    have key : b₁ m * ((q₁ m : ℂ) * t m + 1) = t m + p₁ m := div_mul_cancel₀ _ hm.1
    linear_combination -key
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have h : Tendsto (fun m ↦ (b₁ m - p₁ m) / (1 - q₁ m * b₁ m)) atTop
        (𝓝 ((0 - ((0 : ℝ) : ℂ)) / (1 - ((0 : ℝ) : ℂ) * 0))) :=
      (hb0.sub hp₁.ofReal).div (tendsto_const_nhds.sub (hq₁.ofReal.mul hb0)) (by norm_num)
    simp only [Complex.ofReal_zero, sub_zero, zero_mul, div_one] at h
    exact h.congr' (ht.mono fun m hm ↦ hm.symm)
  have hexp : Tendsto (fun m ↦ Real.exp (-Real.pi * (c₂ m - c₁ m))) atTop (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp ht0
    simp only [Function.comp_def, t, Complex.ofReal_re, Complex.zero_re] at this
    exact this
  have hbot := Real.tendsto_exp_comp_nhds_zero.1 hexp
  have htop : Tendsto (fun m ↦ Real.pi * (c₂ m - c₁ m)) atTop atTop := by
    refine (tendsto_neg_atBot_atTop.comp hbot).congr fun m ↦ ?_
    simp only [Function.comp_apply]
    ring
  refine (htop.atTop_div_const Real.pi_pos).congr fun m ↦ ?_
  field_simp

/-! ### The punctures of every level -/

/-- **Propagation of the punctures along the chain.** If the output puncture converges under the
inverse gauge of level `0` and the input puncture under that of level `N`, both punctures converge
at every level (collapse of the relative gauges across every break). -/
theorem level_punctures (hG : ChainGauges (I := I) y v u r)
    (h0 : Tendsto (fun m ↦ (r 0 m).symm ((u m).val.1.puncture 0 : OnePoint ℂ)) atTop
      (𝓝 ((v 0).val.1.puncture 0 : OnePoint ℂ)))
    (h1 : Tendsto (fun m ↦ (r (Fin.last N) m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
      (𝓝 ((v (Fin.last N)).val.1.puncture 1 : OnePoint ℂ))) (i : Fin (N + 1)) :
    Tendsto (fun m ↦ (r i m).symm ((u m).val.1.puncture 0 : OnePoint ℂ)) atTop
      (𝓝 ((v i).val.1.puncture 0 : OnePoint ℂ)) ∧
    Tendsto (fun m ↦ (r i m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
      (𝓝 ((v i).val.1.puncture 1 : OnePoint ℂ)) := by
  refine ⟨?_, ?_⟩
  · induction i using Fin.induction with
    | zero => exact h0
    | succ k ih =>
      have h := tendsto_of_collapses (hG.collapseUp k) ih
        (unary_puncture_coe_ne (v k.castSucc).val.1)
      refine h.congr fun m ↦ ?_
      simp only [Diffeomorph.apply_symm_apply]
  · induction i using Fin.reverseInduction with
    | last => exact h1
    | cast k ih =>
      have h := tendsto_of_collapses (hG.collapseDown k) ih
        (unary_puncture_coe_ne (v k.succ).val.1).symm
      refine h.congr fun m ↦ ?_
      simp only [Diffeomorph.apply_symm_apply]

/-! ### The external ends are the natural ones -/

/-- The two side labels of a unary domain differ when the labels differ. -/
theorem sideLabels_injective_of_ne (hab : a ≠ b) {j j' : Fin 2}
    (h : Floer.FloerGeometry.sideLabels ![a, b] j' = Floer.FloerGeometry.sideLabels ![a, b] j) :
    j' = j := by
  match j, j', h with
  | 0, 0, _ => rfl
  | 0, 1, h => exact absurd h hab
  | 1, 0, h => exact absurd h (Ne.symm hab)
  | 1, 1, _ => rfl

/-- The swapped output end in half-plane coordinates. -/
theorem tendsto_levelMatrix_inv_zero_infty {dseq : ℕ → PolygonDomain 1} {d' : PolygonDomain 1}
    {ρ : ℕ → SphereAutomorphism}
    (h : Tendsto (fun m ↦ (ρ m).symm ((dseq m).puncture 1 : OnePoint ℂ)) atTop
      (𝓝 (d'.puncture 0 : OnePoint ℂ))) :
    Tendsto (fun m ↦ (levelMatrix (dseq m) d' (ρ m))⁻¹ • ((0 : ℂ) : OnePoint ℂ)) atTop
      (𝓝 OnePoint.infty) := by
  have hc := ((continuous_gl_smul (upperGL d')⁻¹).tendsto _).comp h
  rw [← upperGL_smul_infty d', inv_smul_smul] at hc
  refine hc.congr fun m ↦ ?_
  simp only [Function.comp_apply]
  rw [levelMatrix_inv_smul, upperGL_smul_zero]

/-- **The external ends are the natural ones**: the output puncture converges under the inverse
gauge of level `0` and the input puncture under that of level `N`, provided the labels differ or
the two end chords differ. -/
theorem natural_ends (hG : ChainGauges (I := I) y v u r)
    (hend : a ≠ b ∨ (y 0).val ≠ (y (Fin.last (N + 1))).val) :
    Tendsto (fun m ↦ (r 0 m).symm ((u m).val.1.puncture 0 : OnePoint ℂ)) atTop
      (𝓝 ((v 0).val.1.puncture 0 : OnePoint ℂ)) ∧
    Tendsto (fun m ↦ (r (Fin.last N) m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
      (𝓝 ((v (Fin.last N)).val.1.puncture 1 : OnePoint ℂ)) := by
  obtain ⟨ext, hinj, hends, hcov, hlim⟩ := hG.external
  have key : ∀ (j : Fin 2) (k : Fin (N + 1) × ℕ) (hk : k.2 < 2), ext j = k →
      Tendsto (fun m ↦ (r k.1 m).symm ((u m).val.1.puncture j : OnePoint ℂ)) atTop
        (𝓝 ((v k.1).val.1.puncture ⟨k.2, hk⟩ : OnePoint ℂ)) := by
    rintro j k hk rfl
    exact hlim j hk
  obtain ⟨j₀, hj₀⟩ := hcov 0 0 (by norm_num) fun e ↦
    ⟨fun h ↦ absurd h.2 (by norm_num), fun h ↦ Fin.succ_ne_zero e h.1⟩
  obtain ⟨j₁, hj₁⟩ := hcov (Fin.last N) 1 (by norm_num) fun e ↦
    ⟨fun h ↦ (Fin.castSucc_lt_last e).ne h.1, fun h ↦ absurd h.2 (by norm_num)⟩
  have hne : j₁ ≠ j₀ := by
    intro h
    rw [h, hj₀] at hj₁
    exact absurd (congrArg Prod.snd hj₁) (by norm_num)
  -- the end at level `0` is the output
  have hj₀0 : j₀ = 0 := by
    by_contra hj
    have hj' : j₀ = 1 := by
      match j₀, hj with
      | 1, _ => rfl
    subst hj'
    rcases hend with hab | hch
    · -- the swap contradicts the orientation of the sides
      have hsw : Tendsto (fun m ↦ (r 0 m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
          (𝓝 ((v 0).val.1.puncture 0 : OnePoint ℂ)) := key 1 (0, 0) (by norm_num) hj₀
      have hfar := eventually_norm_gt_of_tendsto_infty
        (tendsto_levelMatrix_inv_zero_infty hsw) 1
      have hp₁ : ((0 : ℝ), (1 : ℝ)) ∈ closedStrip := by
        change (1 : ℝ) ∈ Icc (0 : ℝ) 1; exact ⟨zero_le_one, le_rfl⟩
      have hp₂ : ((0 : ℝ), (0 : ℝ)) ∈ closedStrip := by
        change (0 : ℝ) ∈ Icc (0 : ℝ) 1; exact ⟨le_rfl, zero_le_one⟩
      have hp₃ : ((1 : ℝ), (1 : ℝ)) ∈ closedStrip := by
        change (1 : ℝ) ∈ Icc (0 : ℝ) 1; exact ⟨zero_le_one, le_rfl⟩
      have e₁ := eventually_side_value hG 0 0 hp₁ (unaryFullStripChart_sides (v 0).val.1 0).2
      have e₂ := eventually_side_value hG 0 1 hp₂ (unaryFullStripChart_sides (v 0).val.1 0).1
      have e₃ := eventually_side_value hG 0 0 hp₃ (unaryFullStripChart_sides (v 0).val.1 1).2
      have hexp1 : Real.exp (-Real.pi * 1) < 1 := by
        have h : Real.exp (-Real.pi * 1) < Real.exp 0 :=
          Real.exp_lt_exp.2 (by linarith [Real.pi_pos])
        rwa [Real.exp_zero] at h
      obtain ⟨m, hm₁, hm₂, hm₃, hmI, hmf⟩ :=
        (e₁.and (e₂.and (e₃.and ((eventually_interior_value hG 0).and
          (hfar.mono fun m hm ↦ hm))))).exists
      obtain ⟨j₁', x₁, hl₁, h₁, hs₁, -⟩ := hm₁
      obtain ⟨j₂', x₂, hl₂, h₂, -, hs₂⟩ := hm₂
      obtain ⟨-, x₃, -, h₃, -⟩ := hm₃
      obtain ⟨ζ, hζ, hζim⟩ := hmI
      obtain rfl := sideLabels_injective_of_ne hab hl₁
      obtain rfl := sideLabels_injective_of_ne hab hl₂
      refine not_far_zero (h := levelMatrix (u m).val.1 (v 0).val.1 (r 0 m)) (y₃ := x₃) (hs₁ rfl) (hs₂ rfl)
        hexp1.ne (by linarith [Real.exp_pos (-Real.pi * 1)]) ?_ ?_ ?_ hζ hζim hmf
      · rw [← h₁, stripExp_zero_one, Complex.ofReal_one]
      · rw [← h₂, stripExp_zero_zero, Complex.ofReal_neg, Complex.ofReal_one]
      · rw [← h₃, stripExp_one]
    · -- the end clause matches the output chord
      have h := hends 1
      rw [hj₀] at h
      have h' : (y 0).val = (y (Fin.last (N + 1))).val := Option.some_inj.1 h
      exact hch h'
  have hj₁1 : j₁ = 1 := by
    subst hj₀0
    fin_cases j₁
    · exact absurd rfl hne
    · rfl
  subst hj₀0 hj₁1
  have r0 : Tendsto (fun m ↦ (r 0 m).symm ((u m).val.1.puncture 0 : OnePoint ℂ)) atTop
      (𝓝 ((v 0).val.1.puncture 0 : OnePoint ℂ)) := key 0 (0, 0) (by norm_num) hj₀
  have r1 : Tendsto (fun m ↦ (r (Fin.last N) m).symm ((u m).val.1.puncture 1 : OnePoint ℂ)) atTop
      (𝓝 ((v (Fin.last N)).val.1.puncture 1 : OnePoint ℂ)) :=
    key 1 (Fin.last N, 1) (by norm_num) hj₁
  exact ⟨r0, r1⟩

/-! ### (T1) The parametrized reading -/

/-- **(T1) Native gauge data of a strip chain give strip-level convergence.** On a compact
manifold whose atlas has `TwoPointCharts`, the gauge data of native convergence to the chain
building of the levels `v` (`ChainGaugeData`, a consequence of `ParametrizedConverges`) give
centres `c i m` such that consecutive centres separate, every level is the uniform limit on
compact subsets of the closed strip of the maps translated by its centre, the energies converge to
the sum of the level energies and the class is eventually the sum of the level classes, provided
the two labels differ or the two end chords differ. -/
theorem exists_centres [CompactSpace M] (hTP : TwoPointCharts I M)
    (hG : ChainGaugeData (I := I) y v u)
    (hend : a ≠ b ∨ (y 0).val ≠ (y (Fin.last (N + 1))).val) :
    ∃ c : Fin (N + 1) → ℕ → ℝ,
      (∀ e : Fin N, Tendsto (fun m ↦ c e.succ m - c e.castSucc m) atTop atTop) ∧
      (∀ i, ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
        TendstoUniformlyOn (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c i m))
          (levelStripMap (v i).val.2.solution.toFun (v i).val.1 0) atTop K) ∧
      Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop
        (𝓝 (∑ i, (v i).val.2.solution.energy)) ∧
      (∀ᶠ m in atTop,
        D.configurationClass ![a, b] (unaryInputs D a b (y (Fin.last (N + 1)))) (y 0) (u m) =
          ∑ i, D.configurationClass ![a, b] (unaryInputs D a b (y i.succ)) (y i.castSucc) (v i)) := by
  obtain ⟨r, hG⟩ := hG
  obtain ⟨h0, h1⟩ := natural_ends hG hend
  have hlev := fun i ↦ level_nearIdentity hG i (level_punctures hG h0 h1 i).1
    (level_punctures hG h0 h1 i).2
  choose c p q hp hq hF using hlev
  refine ⟨c, fun e ↦ tendsto_centre_sub hG e (hp _) (hq _) (hF _) (hp _) (hq _) (hF _),
    fun i K hK hKS ↦ level_tendstoUniformlyOn hTP hG i (hp i) (hq i) (hF i) hK hKS,
    hG.energy, hG.classEq⟩

end JainFirst.Unconditional.NativeStripConvergence
