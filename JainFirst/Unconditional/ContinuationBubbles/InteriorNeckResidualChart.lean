module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.CompactQuadraticBounds
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-! The true two boundary circles control the total area in a Darboux
chart. The coefficient is independent of the length of the annulus. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology RealInnerProductSpace

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IV" => 𝓘(ℝ, V)
local notation "IW" => 𝓘(ℝ, W)

private theorem mfderiv_self_as_fderiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (x : X) :
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,Y) f x : X →L[ℝ] Y) = fderiv ℝ f x := by
  rw [mfderiv_eq_fderiv]
  rfl

omit [IsManifold I ∞ M] in
/-- The original ambient immersion controls derivatives in a Darboux
coordinate chart uniformly on any fixed compact chart image. -/
theorem exists_interior_chart_fderiv_le_ambient
    {e : M → W} (he : IsImmersion I IW ∞ e)
    (ψ : PartialDiffeomorph I IV M V ∞)
    {K : Set V} (hK : IsCompact K) (hKT : K ⊆ ψ.target) :
    ∃ C > 0, ∀ {u : ℂ → M} {z : ℂ}, MDifferentiableAt IC I u z →
      u z ∈ ψ.source → ψ (u z) ∈ K →
      ‖fderiv ℝ (ψ ∘ u) z‖ ≤ C * ‖fderiv ℝ (e ∘ u) z‖ := by
  let B : V → W := e ∘ ψ.symm
  have hB : ContDiffOn ℝ ∞ B ψ.target :=
    contMDiffOn_iff_contDiffOn.1 (he.contMDiff.comp_contMDiffOn ψ.symm.contMDiffOn)
  have hBcont := hB.continuousOn_fderiv_of_isOpen ψ.open_target (by simp)
  have hMap : MapsTo (Prod.fst : V × V → V) (K ×ˢ sphere 0 1) ψ.target :=
    fun _ hq ↦ hKT hq.1
  have hUnit : ContinuousOn (fun q : V × V ↦ ‖fderiv ℝ B q.1 q.2‖)
      (K ×ˢ sphere 0 1) :=
    ((hBcont.comp continuous_fst.continuousOn hMap).clm_apply
      continuous_snd.continuousOn).norm
  have hInj (y : V) (hy : y ∈ ψ.target) : Injective (fderiv ℝ B y) := by
    rw [← mfderiv_self_as_fderiv B y,mfderiv_comp y (he.contMDiff.mdifferentiableAt (by simp))
      (ψ.symm.mdifferentiableAt (by simp) hy)]
    apply (he.mfderiv_injective (by simp) (ψ.symm y)).comp
    intro v w h
    have h' := congrArg (mfderiv I IV ψ (ψ.symm y)) h
    exact (ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hy
      (show TangentSpace IV y from v)).symm.trans (h'.trans
        (ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hy (show TangentSpace IV y from w)))
  obtain ⟨μ,hμ,hMin⟩ := compact_minimum_on_unit_sphere hK hUnit (by
    intro y hy a ha
    apply norm_pos_iff.2
    intro haz
    have h0 : a = 0 := hInj y (hKT hy) (haz.trans (map_zero _).symm)
    simp [h0] at ha)
  have hLower (y : V) (hy : y ∈ K) (a : V) : μ*‖a‖ ≤ ‖fderiv ℝ B y a‖ := by
    by_cases h : a = 0
    · simp [h]
    have hn : 0 < ‖a‖ := norm_pos_iff.2 h
    have ha : ‖a‖⁻¹ • a ∈ sphere (0 : V) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le)]
      exact inv_mul_cancel₀ hn.ne'
    have h' := hMin y hy (‖a‖⁻¹ • a) ha
    change μ ≤ ‖fderiv ℝ B y (‖a‖⁻¹ • a)‖ at h'
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),
      ← div_eq_inv_mul] at h'
    exact (le_div_iff₀ hn).1 h'
  refine ⟨μ⁻¹,inv_pos.mpr hμ,?_⟩
  intro u z hu huψ huK
  let Y := fderiv ℝ (ψ ∘ u) z
  let Z := fderiv ℝ (e ∘ u) z
  have hD : fderiv ℝ B (ψ (u z)) ∘L Y = Z := by
    have hNear : B ∘ (ψ ∘ u) =ᶠ[𝓝 z] e ∘ u := by
      filter_upwards [hu.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds huψ)] with x hx
      change e (ψ.symm (ψ (u x))) = e (u x)
      exact congrArg e (ψ.left_inv hx)
    have hBdiff : DifferentiableAt ℝ B (ψ (u z)) :=
      (hB.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source huψ))).differentiableAt (by simp)
    have hUdiff : DifferentiableAt ℝ (ψ ∘ u) z :=
      mdifferentiableAt_iff_differentiableAt.1 ((ψ.mdifferentiableAt (by simp) huψ).comp z hu)
    change fderiv ℝ B (ψ (u z)) ∘L fderiv ℝ (ψ ∘ u) z = fderiv ℝ (e ∘ u) z
    rw [← hNear.fderiv_eq, fderiv_comp z hBdiff hUdiff]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  have h := hLower (ψ (u z)) huK (Y a)
  rw [← ContinuousLinearMap.comp_apply,hD] at h
  rw [mul_assoc, ← div_eq_inv_mul]
  exact (le_div_iff₀ hμ).2 (by
    rw [mul_comm ‖Y a‖]
    exact h.trans (Z.le_opNorm a))

/-- In a Darboux chart, the true area of the entire annulus is bounded by
the square of its radius-scaled ambient derivative on the two circles only.
In particular no logarithmic modulus factor occurs. -/
theorem exists_interior_darboux_neck_area_le_scaled_gradient
    {e : M → W} (he : IsImmersion I IW ∞ e)
    (ψ : PartialDiffeomorph I IV M V ∞) (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V)
    (hg : ∀ v w, ω₀ v (J₀ w) = inner ℝ v w)
    (hDarboux : ∀ y ∈ ψ.target, ∀ v w, boundaryChartForm form ψ y ![v,w] = ω₀ v w)
    {K : Set V} (hK : IsCompact K) (hKT : K ⊆ ψ.target) :
    ∃ C > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω → ContMDiffOn IC I 3 u Ω →
      MapsTo u Ω ψ.source →
      ∀ {z₀ : ℂ} {a b ξ : ℝ}, 0 < a → a ≤ b → 0 ≤ ξ →
        interiorNeckAnnulus z₀ a b ⊆ Ω →
        MapsTo (ψ ∘ u) (interiorNeckAnnulus z₀ a b) K →
        (∀ r ∈ ({a,b} : Set ℝ), ∀ z ∈ sphere z₀ r,
          r * ‖fderiv ℝ (e ∘ u) z‖ ≤ ξ) →
        |∫ z in interiorNeckAnnulus z₀ a b, boundaryAreaDensity form u univ z| ≤ C*ξ^2 := by
  obtain ⟨B,hB,hCmp⟩ := exists_interior_chart_fderiv_le_ambient he ψ hK hKT
  refine ⟨2*Real.pi*B^2,by positivity,?_⟩
  intro u Ω hΩ hu huψ z₀ a b ξ ha hab hξ hAnn hMaps hBound
  let S := interiorNeckAnnulus z₀ a b
  let f := ψ ∘ u
  have hF : ContDiffOn ℝ 3 f Ω :=
    contMDiffOn_iff_contDiffOn.1 ((ψ.contMDiffOn.of_le (by simp)).comp hu huψ)
  have hDiff (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ 3 f z := hF.contDiffAt (hΩ.mem_nhds (hAnn hz))
  have hAeq : (∫ z in S, boundaryAreaDensity form u univ z) =
      ∫ z in S, ω₀ (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I) := by
    apply setIntegral_congr_fun (show IsCompact S from isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
    intro z hz
    have huD := (hu.contMDiffAt (hΩ.mem_nhds (hAnn hz))).mdifferentiableAt (by simp)
    have hZ := huψ (hAnn hz)
    have hdist (v : ℂ) : fderiv ℝ f z v = mfderiv I IV ψ (u z) (mfderiv IC I u z v) := by
      rw [← mfderiv_self_as_fderiv f z, mfderiv_comp z (ψ.mdifferentiableAt (by simp) hZ) huD]
      rfl
    change boundaryAreaDensity form u univ z = ω₀ (fderiv ℝ f z 1) (fderiv ℝ f z Complex.I)
    rw [← hDarboux (f z) (hKT (hMaps hz)), hdist,hdist]
    change _ = boundaryChartForm form ψ (ψ (u z))
      ![mfderiv I IV ψ (u z) (mfderiv IC I u z (1 : ℂ)),
        mfderiv I IV ψ (u z) (mfderiv IC I u z Complex.I)]
    rw [boundaryChartForm_apply_mfderiv form ψ hZ,boundaryAreaDensity,mfderivWithin_univ]
  have hLoop (r : ℝ) (hr : r ∈ Icc a b) (hr' : r ∈ ({a,b} : Set ℝ)) :
      (∫ θ in -Real.pi..Real.pi, ‖deriv (f ∘ circleMap z₀ r) θ‖ ^ 2) ≤
        2*Real.pi*(B*ξ)^2 := by
    have hr0 : 0 ≤ r := ha.le.trans hr.1
    have hMem (θ : ℝ) : circleMap z₀ r θ ∈ S :=
      circleMap_mem_setOf_le_norm_sub_le ha.le hr θ
    have hDer (θ : ℝ) : deriv (f ∘ circleMap z₀ r) θ =
        fderiv ℝ f (circleMap z₀ r θ) (circleMap 0 r θ * Complex.I) :=
      (((hDiff _ (hMem θ)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
        (hasDerivAt_circleMap z₀ r θ)).deriv
    have hCont : Continuous (fun θ ↦ ‖deriv (f ∘ circleMap z₀ r) θ‖ ^ 2) := by
      simp_rw [hDer]
      refine (Continuous.clm_apply ?_ ((continuous_circleMap 0 r).mul continuous_const)).norm.pow 2
      exact continuous_iff_continuousAt.mpr fun θ ↦
        ((hDiff _ (hMem θ)).continuousAt_fderiv (by norm_num)).comp (continuous_circleMap _ _).continuousAt
    have hpoint (θ : ℝ) : ‖deriv (f ∘ circleMap z₀ r) θ‖ ≤ B*ξ := by
      let z := circleMap z₀ r θ
      have hz := hMem θ
      have hzS : z ∈ sphere z₀ r := by
        rw [mem_sphere,dist_eq_norm]
        simp [z, circleMap, Complex.norm_exp,abs_of_nonneg hr0]
      have huD := (hu.contMDiffAt (hΩ.mem_nhds (hAnn hz))).mdifferentiableAt (by norm_num)
      have hComp := hCmp huD (huψ (hAnn hz)) (hMaps hz)
      change ‖fderiv ℝ f z‖ ≤ B * ‖fderiv ℝ (e ∘ u) z‖ at hComp
      rw [hDer]
      calc
        _ ≤ ‖fderiv ℝ f z‖ * ‖circleMap 0 r θ * Complex.I‖ := (fderiv ℝ f z).le_opNorm _
        _ = r * ‖fderiv ℝ f z‖ := by rw [norm_mul, norm_I, mul_one,norm_circleMap_zero,abs_of_nonneg hr0,mul_comm]
        _ ≤ r * (B * ‖fderiv ℝ (e ∘ u) z‖) := mul_le_mul_of_nonneg_left hComp hr0
        _ = B * (r * ‖fderiv ℝ (e ∘ u) z‖) := by ring
        _ ≤ B * ξ := mul_le_mul_of_nonneg_left (hBound r hr' z hzS) hB.le
    calc
      _ ≤ ∫ _ in -Real.pi..Real.pi, (B*ξ)^2 := by
        apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hCont.intervalIntegrable _ _) (intervalIntegrable_const)
        intro θ _
        gcongr
        exact hpoint θ
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  rw [hAeq]
  have hIso := ω₀.abs_integral_fderiv_apply_annulus_le z₀ hg ha.le hab
    (fun z hz ↦ (hDiff z hz).of_le (by norm_num))
  have ha' : a ∈ ({a,b} : Set ℝ) := by simp
  have hb' : b ∈ ({a,b} : Set ℝ) := by simp
  refine hIso.trans ?_
  change (1/2 : ℝ) * ((∫ θ in -Real.pi..Real.pi, ‖deriv (f ∘ circleMap z₀ b) θ‖ ^ 2) +
       ∫ θ in -Real.pi..Real.pi, ‖deriv (f ∘ circleMap z₀ a) θ‖ ^ 2) ≤ _
  nlinarith only [hLoop a ⟨le_rfl,hab⟩ ha',hLoop b ⟨hab,le_rfl⟩ hb']

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_chart_fderiv_le_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_chart_fderiv_le_ambient

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_darboux_neck_area_le_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_darboux_neck_area_le_scaled_gradient
