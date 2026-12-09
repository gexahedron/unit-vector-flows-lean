module

public import JainFirst.StripBoundaryTail
public import JainFirst.StripEnergyClass
import all JainFirst.StripEnergyClass
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue

/-!
# Mean-value estimates across a strip end

Fixed half-discs at the two edges and discs in the interior cover the strip width.
The domain changes preserve area. Smooth chart transitions bound the pointwise
differentials in the same target coordinates, uniformly near the limiting point.
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "Q" => 𝓘(ℝ, ℂ)
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

private def stripLinear (reverse : Bool) : ℂ ≃L[ℝ] ℝ × ℝ :=
  if reverse then equivRealProdCLM.trans (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
  else equivRealProdCLM

private def stripParam (reverse : Bool) (p : ℝ × ℝ) (z : ℂ) : ℝ × ℝ :=
  p + stripLinear reverse z

private theorem stripLinear_apply (reverse : Bool) (z : ℂ) :
    stripLinear reverse z = if reverse then (-z.re, -z.im) else (z.re, z.im) := by
  cases reverse <;> rfl

private theorem hasFDerivAt_stripParam (reverse : Bool) (p : ℝ × ℝ) (z : ℂ) :
    HasFDerivAt (stripParam reverse p) (stripLinear reverse).toContinuousLinearMap z :=
  (stripLinear reverse).hasFDerivAt.const_add p

private theorem measurePreserving_stripParam (reverse : Bool) (p : ℝ × ℝ) :
    MeasurePreserving (stripParam reverse p) volume volume := by
  have hadd : MeasurePreserving (fun z : ℝ × ℝ ↦ p + z) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume p.1).prod (measurePreserving_add_left volume p.2)
  refine hadd.comp ?_
  cases reverse
  · exact volume_preserving_equiv_real_prod
  · have hneg : MeasurePreserving (fun z : ℝ × ℝ ↦ -z) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
        (Measure.measurePreserving_neg (volume : Measure ℝ))
    exact hneg.comp volume_preserving_equiv_real_prod

private theorem measurableEmbedding_stripParam (reverse : Bool) (p : ℝ × ℝ) :
    MeasurableEmbedding (stripParam reverse p) :=
  (Homeomorph.addLeft p).toMeasurableEquiv.measurableEmbedding.comp
    (stripLinear reverse).toHomeomorph.toMeasurableEquiv.measurableEmbedding

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem mfderivWithin_stripParam {u : ℝ × ℝ → M} {D : Set ℂ}
    {reverse : Bool} {p : ℝ × ℝ} {z : ℂ} (hD : UniqueMDiffWithinAt Q D z)
    (hu : MDifferentiableWithinAt P I u S (stripParam reverse p z))
    (hm : MapsTo (stripParam reverse p) D S) :
    mfderivWithin Q I (u ∘ stripParam reverse p) D z =
      (mfderivWithin P I u S (stripParam reverse p z)).comp
        (stripLinear reverse).toContinuousLinearMap := by
  exact ((hu.hasMFDerivWithinAt.comp z
    (hasFDerivAt_stripParam reverse p z).hasMFDerivAt.hasMFDerivWithinAt hm).mfderivWithin hD)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem stripParam_transport {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn P I 3 u S)
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁))
    {D : Set ℂ} (hD : UniqueDiffOn ℝ D) {reverse : Bool} {p : ℝ × ℝ}
    (hm : MapsTo (stripParam reverse p) D S) :
    ContMDiffOn Q I 3 (u ∘ stripParam reverse p) D ∧
      ∀ z ∈ D,
        (mfderivWithin Q I (u ∘ stripParam reverse p) D z Complex.I =
          J (u (stripParam reverse p z))
            (mfderivWithin Q I (u ∘ stripParam reverse p) D z (1 : ℂ))) ∧
        boundaryAreaDensity form (u ∘ stripParam reverse p) D z =
          stripSymplecticAreaDensity form u (stripParam reverse p z) := by
  have hp : ContDiff ℝ 3 (stripParam reverse p) :=
    contDiff_const.add (stripLinear reverse).contDiff
  refine ⟨hu.comp hp.contMDiff.contMDiffOn hm, fun z hz ↦ ?_⟩
  have h := mfderivWithin_stripParam (hD.uniqueMDiffOn z hz)
    (hu.mdifferentiableOn (by norm_num) _ (hm hz)) hm
  rw [boundaryAreaDensity, h]
  cases reverse
  · exact ⟨hcr _ (hm hz), form.eval₂_apply _ _ _⟩
  · let y := stripParam true p z
    let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (u y) := mfderivWithin P I u S y
    change A (-e₂) = J (u y) (A (-e₁)) ∧
      form.eval₂ (u y) (A (-e₁)) (A (-e₂)) = stripSymplecticAreaDensity form u y
    have hc : A e₂ = J (u y) (A e₁) := hcr y (hm hz)
    rw [map_neg A, map_neg A]
    refine ⟨(congrArg Neg.neg hc).trans (map_neg (J.toEndomorphism (u y)) _).symm, ?_⟩
    rw [SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg]
    exact form.eval₂_apply _ _ _

private theorem integral_stripParam_le_tail {e : ℝ × ℝ → ℝ} (hei : IntegrableOn e S)
    (hen : ∀ z ∈ S, 0 ≤ e z) {D : Set ℂ} (_hD : MeasurableSet D) {reverse : Bool}
    {p : ℝ × ℝ} {s : ℝ} (hm : MapsTo (stripParam reverse p) D (Ici s ×ˢ T)) :
    (∫ z in D, e (stripParam reverse p z)) ≤ ∫ z in Ici s ×ˢ T, e z := by
  have hmp := measurePreserving_stripParam reverse p
  have hme := measurableEmbedding_stripParam reverse p
  rw [← hmp.setIntegral_image_emb hme e D]
  exact setIntegral_mono_set (hei.mono_set (prod_mono (subset_univ _) le_rfl))
    (by
      filter_upwards [self_mem_ae_restrict (measurableSet_Ici.prod measurableSet_Icc)] with z hz
      exact hen z ⟨mem_univ _, hz.2⟩)
    (hm.image_subset.eventuallySubset)

omit [FiniteDimensional ℝ V] in
private theorem norm_stripParam_deriv {v : ℝ × ℝ → V} {D : Set ℂ} {reverse : Bool}
    {p : ℝ × ℝ} {z : ℂ} (hD : UniqueDiffWithinAt ℝ D z)
    (hv : DifferentiableWithinAt ℝ v S (stripParam reverse p z))
    (hm : MapsTo (stripParam reverse p) D S) :
    ‖fderivWithin ℝ v S (stripParam reverse p z)‖ ≤
      ‖fderivWithin ℝ (v ∘ stripParam reverse p) D z‖ *
        ‖(stripLinear reverse).symm.toContinuousLinearMap‖ := by
  have h := (hv.hasFDerivWithinAt.comp z (hasFDerivAt_stripParam reverse p z).hasFDerivWithinAt
    hm).fderivWithin hD
  have heq : fderivWithin ℝ v S (stripParam reverse p z) =
      (fderivWithin ℝ (v ∘ stripParam reverse p) D z).comp
        (stripLinear reverse).symm.toContinuousLinearMap := by
    rw [h]
    exact ContinuousLinearMap.ext fun w ↦ by simp
  exact heq ▸ ContinuousLinearMap.opNorm_comp_le _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ V] in
private theorem stripParam_transition
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (χ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)
    {D : Set ℂ} {f : ℂ → M} {z : ℂ} (hz : z ∈ D) (hD : UniqueDiffWithinAt ℝ D z)
    (hu : ContMDiffOn Q I 1 f D) (hχ : MapsTo f D χ.source) (hψ : MapsTo f D ψ.source) :
    ‖fderivWithin ℝ (ψ ∘ f) D z‖ ≤ ‖fderiv ℝ (ψ ∘ χ.symm) (χ (f z))‖ *
      ‖fderivWithin ℝ (χ ∘ f) D z‖ := by
  have htr : DifferentiableAt ℝ (ψ ∘ χ.symm) (χ (f z)) := by
    have hd := ψ.mdifferentiableAt (by simp) (hψ hz)
    rw [← χ.left_inv (hχ hz)] at hd
    exact (hd.comp _ (χ.symm.mdifferentiableAt (by simp) (χ.map_source (hχ hz)))).differentiableAt
  have hf : DifferentiableWithinAt ℝ (χ ∘ f) D z :=
    (contMDiffOn_iff_contDiffOn.mp ((χ.contMDiffOn.of_le (by simp)).comp hu hχ)).differentiableOn
      one_ne_zero z hz
  have heq : EqOn ((ψ ∘ χ.symm) ∘ (χ ∘ f)) (ψ ∘ f) D :=
    fun w hw ↦ congrArg (ψ : M → V) (χ.left_inv (hχ hw))
  rw [← fderivWithin_congr' heq hz, fderiv_comp_fderivWithin z htr hf hD]
  exact ContinuousLinearMap.opNorm_comp_le _ _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem exists_stripEnd_compactChart {x : M}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : x ∈ ψ.source)
    {u : ℝ × ℝ → M} (hlim : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 x)) :
    ∃ K : Set V, IsCompact K ∧ K ⊆ ψ.target ∧
      ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, u (s, t) ∈ ψ.source ∧ ψ (u (s, t)) ∈ K := by
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.mp ψ.open_target _ (ψ.map_source hx)
  let K := closedBall (ψ x) (r / 2)
  refine ⟨K, isCompact_closedBall _ _, (closedBall_subset_ball (by linarith)).trans hrK, ?_⟩
  have hψ := (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hx)).continuousAt
  exact eventually_prod_principal_iff.mp <| (hlim.eventually (ψ.open_source.mem_nhds hx)).and
    ((hψ.tendsto.comp hlim).eventually (closedBall_mem_nhds _ (half_pos hr)))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem stripEnd_area_nonneg {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J) {u : ℝ × ℝ → M}
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁)) :
    ∀ z ∈ S, 0 ≤ stripSymplecticAreaDensity form u z := by
  intro z hz
  rw [stripSymplecticAreaDensity, hcr z hz, ← SmoothBundleForm.eval₂_apply]
  let v := mfderivWithin P I u S z e₁
  change 0 ≤ form.eval₂ _ v (J _ v)
  by_cases hv : v = 0
  · rw [hv, SmoothBundleForm.eval₂_zero_left]
  · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ hv).le

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem norm_sq_le_mul_of_stripEnd_boundary
    {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {n : ℕ} {L : Set M} {x : M}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : x ∈ ψ.source)
    (χ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hxχ : x ∈ χ.source) (hL : χ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
    (hstd : ∀ y ∈ χ.target ∩ (boundaryPlane n : Set _),
      J.chartPushforward χ.toOpenPartialHomeomorph y = boundaryStandardComplex n)
    (upper : Bool) {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 3 u S)
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁))
    (hbd : ∀ s : ℝ, u (s, if upper then 1 else 0) ∈ L)
    (hlim : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 x))
    (he : IntegrableOn (stripSymplecticAreaDensity form u) S) :
    ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, (if upper then 3 / 4 ≤ t else t ≤ 1 / 4) →
      ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ^ 2 ≤
        C * ∫ z in Ici (s - 1) ×ˢ T, stripSymplecticAreaDensity form u z := by
  let e := stripSymplecticAreaDensity form u
  have hen := stripEnd_area_nonneg hJ hcr
  obtain ⟨K, hK, hKχ, hKmap⟩ := exists_stripEnd_compactChart χ hxχ hlim
  obtain ⟨_, _, B, ε, _, _, hB, hε, hmean⟩ :=
    exists_lagrangianBoundaryChart_meanValue hJ χ hL hstd hK hKχ
  let γ : BoundaryCoordinates n → V := ψ ∘ χ.symm
  have hO : IsOpen (χ.target ∩ χ.symm ⁻¹' ψ.source) :=
    χ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage χ.open_target ψ.open_source
  have hγ : ContDiffOn ℝ 1 γ (χ.target ∩ χ.symm ⁻¹' ψ.source) := contMDiffOn_iff_contDiffOn.mp
    ((ψ.contMDiffOn.of_le (by simp)).comp
      ((χ.symm.contMDiffOn.of_le (by simp)).mono inter_subset_left) inter_subset_right)
  have hγₓ : χ x ∈ χ.target ∩ χ.symm ⁻¹' ψ.source := by
    refine ⟨χ.map_source hxχ, ?_⟩
    change (χ.symm : BoundaryCoordinates n → M) (χ x) ∈ ψ.source
    rw [show (χ.symm : BoundaryCoordinates n → M) (χ x) = x from χ.left_inv hxχ]
    exact hx
  have hDγ : ContinuousAt (fderiv ℝ γ) (χ x) :=
    ((hγ.of_le le_rfl).fderiv_of_isOpen hO (m := 0) (by simp)).continuousOn.continuousAt
      (hO.mem_nhds hγₓ)
  let A := ‖fderiv ℝ γ (χ x)‖ + 1
  have hA₀ : 0 < A := by dsimp [A]; positivity
  have hA : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, ‖fderiv ℝ γ (χ (u (s, t)))‖ ≤ A :=
    eventually_prod_principal_iff.mp <| ((hDγ.norm.tendsto.comp
      ((χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hxχ)).continuousAt.tendsto.comp
        hlim)).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
  have hψmap := eventually_prod_principal_iff.mp (hlim.eventually (ψ.open_source.mem_nhds hx))
  have htend := (tendsto_stripTailIntegrals_zero he).1
  have hsmall : ∀ᶠ s : ℝ in atTop, (∫ z in Ici (s - 1) ×ˢ T, e z) < ε :=
    (htend.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).eventually (gt_mem_nhds hε)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp (hKmap.and hψmap)
  let N := ‖(stripLinear upper).symm.toContinuousLinearMap‖
  let d := Real.pi * (1 / 12 : ℝ) ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨1 + (A * N) ^ 2 * (B / d), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (s₀ + 1), hsmall, hA] with s hs hsε hAs
  rintro t ht hside
  let p : ℝ × ℝ := (s, if upper then 1 else 0)
  let w := stripParam upper p
  let f := u ∘ w
  let D := boundaryHalfPlane ∩ ball (0 : ℂ) (1 / 2)
  let D' := boundaryHalfPlane ∩ ball (0 : ℂ) (1 / 3)
  have hsub : D' ⊆ D := inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  have hmaps : MapsTo w D (Ici (s - 1) ×ˢ T) := by
    intro y hy
    have hi : 0 ≤ y.im := hy.1
    have hy' : ‖y‖ < 1 / 2 := by simpa using hy.2
    have hr := abs_le.mp (Complex.abs_re_le_norm y)
    have hm := Complex.abs_im_le_norm y
    have hlt : y.im < 1 / 2 := by simpa only [abs_of_nonneg hi] using hm.trans_lt hy'
    cases upper <;> simp only [w, stripParam, stripLinear_apply, p, Prod.fst_add,
      Prod.snd_add, Bool.false_eq_true, ↓reduceIte, mem_prod, mem_Ici, mem_Icc] <;>
      constructor <;> first | linarith [hr.1, hr.2] | constructor <;> linarith
  have hmapsS : MapsTo w D S := hmaps.mono_right (prod_mono (subset_univ _) le_rfl)
  have hsnear (y : ℂ) (hy : y ∈ D) : s₀ ≤ (w y).1 := by
    exact (show s₀ ≤ s - 1 by linarith only [hs]).trans (hmaps hy).1
  have hmapsχ (y : ℂ) (hy : y ∈ D) : f y ∈ χ.source ∧ χ (f y) ∈ K :=
    (hs₀ _ (hsnear y hy)).1 _ (hmaps hy).2
  have hmapsψ : MapsTo f D ψ.source := fun y hy ↦
    (hs₀ _ (hsnear y hy)).2 _ (hmaps hy).2
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  obtain ⟨hf, htr⟩ := stripParam_transport (form := form) hu hcr hD hmapsS
  have hder (y : ℂ) (hy : y ∈ D) :
      mfderivWithin Q I f D y = mfderivWithin Q I f boundaryHalfPlane y :=
    mfderivWithin_inter (isOpen_ball.mem_nhds hy.2)
  have hdensity (y : ℂ) (hy : y ∈ D') :
      boundaryAreaDensity form f boundaryHalfPlane y = e (w y) := by
    have h : boundaryAreaDensity form f D y = e (w y) := (htr y (hsub hy)).2
    unfold boundaryAreaDensity at h
    rw [hder y (hsub hy)] at h
    exact h
  have hD' : MeasurableSet D' :=
    (measurableSet_le measurable_const Complex.continuous_im.measurable).inter measurableSet_ball
  have harea : (∫ y in D', boundaryAreaDensity form f boundaryHalfPlane y) ≤
      ∫ z in Ici (s - 1) ×ˢ T, e z := by
    rw [setIntegral_congr_fun hD' hdensity]
    exact integral_stripParam_le_tail he hen hD' (hmaps.mono_left hsub)
  let z := ((if upper then 1 - t else t) : ℝ) * Complex.I
  have hz₀ : 0 ≤ z.im := by
    cases upper
    · simpa [z, Complex.mul_im] using ht.1
    · simpa [z, Complex.mul_im] using sub_nonneg.mpr ht.2
  have hz : ‖z‖ ≤ 1 / 4 := by
    cases upper
    · have hside' : t ≤ 1 / 4 := hside
      simpa [z, norm_mul, Real.norm_of_nonneg ht.1] using hside'
    · have hside' : 3 / 4 ≤ t := hside
      have ht' : 1 - t ≤ 1 / 4 := by linarith
      change ‖((1 - t : ℝ) : ℂ) * Complex.I‖ ≤ 1 / 4
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      exact ht'
  have hwz : w z = (s, t) := by
    cases upper <;> ext <;>
      simp [w, stripParam, stripLinear_apply, z, p, Complex.mul_re, Complex.mul_im]
  have hball : ball z (1 / 12) ⊆ ball (0 : ℂ) (1 / 3) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hzD : z ∈ D := hsub ⟨hz₀, hball (mem_ball_self (by norm_num))⟩
  have hbd' (y : ℂ) (_ : y ∈ ball (0 : ℂ) (1 / 3)) (hy : y.im = 0) : f y ∈ L := by
    cases upper
    · simpa [f, w, stripParam, stripLinear_apply, p, hy] using hbd (s + y.re)
    · simpa [f, w, stripParam, stripLinear_apply, p, hy] using hbd (s + -y.re)
  have h := ((hmean (show (0 : ℂ).im = 0 by simp) hz₀ (by norm_num) (by norm_num) hball
    hf (fun y hy ↦ (hmapsχ y hy).1) (fun y hy ↦ by
      rw [← hder y hy]
      exact (htr y hy).1) hbd' (fun y hy ↦ (hmapsχ y (hsub hy)).2)).2.2
        (harea.trans_lt hsε)).2
  have hχD : ‖fderivWithin ℝ (χ ∘ f) D z‖ ^ 2 ≤
      (B / d) * ∫ v in Ici (s - 1) ×ˢ T, e v := by
    rw [show fderivWithin ℝ (χ ∘ f) D z = fderivWithin ℝ (χ ∘ f) boundaryHalfPlane z from
      fderivWithin_inter (isOpen_ball.mem_nhds hzD.2)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have hh := h.trans (mul_le_mul_of_nonneg_left harea hB.le)
    change d * ‖fderivWithin ℝ (χ ∘ f) boundaryHalfPlane z‖ ^ 2 ≤ _ at hh
    rwa [mul_comm d] at hh
  have hdψ : DifferentiableWithinAt ℝ (ψ ∘ u) S (w z) := by
    have hd : MDifferentiableAt I 𝓘(ℝ, V) (ψ : M → V) (u (w z)) :=
      ψ.mdifferentiableAt (by simp) (hmapsψ hzD)
    exact (hd.comp_mdifferentiableWithinAt (w z)
      (hu.mdifferentiableOn (by norm_num) _ (hmapsS hzD))).differentiableWithinAt
  have hc := norm_stripParam_deriv (hD z hzD) hdψ hmapsS
  have hTrans := stripParam_transition ψ χ hzD (hD z hzD) (hf.of_le (by norm_num))
    (fun y hy ↦ (hmapsχ y hy).1) hmapsψ
  have hAT : ‖fderiv ℝ γ (χ (f z))‖ ≤ A := by
    change ‖fderiv ℝ γ (χ (u (w z)))‖ ≤ A
    rw [hwz]
    exact hAs t ht
  have hnorm : ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤
      A * N * ‖fderivWithin ℝ (χ ∘ f) D z‖ := by
    rw [← hwz]
    refine hc.trans ?_
    change _ ≤ A * N * _
    rw [mul_right_comm A N]
    exact mul_le_mul_of_nonneg_right
      (hTrans.trans (mul_le_mul_of_nonneg_right hAT (norm_nonneg _))) (norm_nonneg _)
  calc
    _ ≤ (A * N * ‖fderivWithin ℝ (χ ∘ f) D z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (A * N) ^ 2 * ((B / d) * ∫ v in Ici (s - 1) ×ˢ T, e v) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hχD (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (setIntegral_nonneg (measurableSet_Ici.prod measurableSet_Icc)
          (fun y hy ↦ hen y ⟨mem_univ _, hy.2⟩))

omit [FiniteDimensional ℝ E] in
private theorem norm_sq_le_mul_of_stripEnd_interior
    {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {x : M} (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : x ∈ ψ.source)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 3 u S)
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁))
    (hlim : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 x))
    (he : IntegrableOn (stripSymplecticAreaDensity form u) S) :
    ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
      ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ^ 2 ≤
        C * ∫ z in Ici (s - 1) ×ˢ T, stripSymplecticAreaDensity form u z := by
  let e := stripSymplecticAreaDensity form u
  have hen := stripEnd_area_nonneg hJ hcr
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJ' : ContDiffOn ℝ ∞ J' ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  obtain ⟨K, hK, hKψ, hmaps⟩ := exists_stripEnd_compactChart ψ hx hlim
  have hJsq (y : V) (hy : y ∈ K) : ∀ v, J' y (J' y v) = -v := by
    simpa only [J', SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKψ hy) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKψ hy)))
        (ψ.symm.mdifferentiableAt (by simp) (hKψ hy))
  obtain ⟨ε, hε, hmean⟩ :=
    TauCeti.exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball
      ψ.open_target (hJ'.of_le (by simp)) hK hKψ hJsq
  obtain ⟨a, _, ha, _, hcoer⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKψ
  obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn (hJ'.continuousOn.mono hKψ)
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hmaps
  have htend := (tendsto_stripTailIntegrals_zero he).1
  have hsmall : ∀ᶠ s : ℝ in atTop, (∫ z in Ici (s - 1) ×ˢ T, e z) < a * ε :=
    (htend.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).eventually
      (gt_mem_nhds (mul_pos ha hε))
  let N := ‖(stripLinear false).symm.toContinuousLinearMap‖ * (1 + max m 0)
  let d := Real.pi * (1 / 8 : ℝ) ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨1 + N ^ 2 * (8 / (d * a)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (s₀ + 1), hsmall] with s hs hsε
  intro t ht
  let w := stripParam false (s, t)
  let f := u ∘ w
  let g := ψ ∘ f
  let D := ball (0 : ℂ) (1 / 6)
  let D' := ball (0 : ℂ) (1 / 8)
  have hsub : D' ⊆ D := ball_subset_ball (by norm_num)
  have hclose : closedBall (0 : ℂ) (1 / 8) ⊆ D := closedBall_subset_ball (by norm_num)
  have hw0 : w 0 = (s, t) := by simp [w, stripParam]
  have hw : MapsTo w D (Ici (s - 1) ×ˢ T) := by
    intro z hz
    have hz' : ‖z‖ < 1 / 6 := by simpa [D] using hz
    have hr := abs_le.mp (Complex.abs_re_le_norm z)
    have hi := abs_le.mp (Complex.abs_im_le_norm z)
    change s - 1 ≤ s + z.re ∧ 0 ≤ t + z.im ∧ t + z.im ≤ 1
    exact ⟨by linarith [hr.1], by linarith [ht.1, hi.1], by linarith [ht.2, hi.2]⟩
  have hwS : MapsTo w D S := hw.mono_right (prod_mono (subset_univ _) le_rfl)
  have hψ (z : ℂ) (hz : z ∈ D) : f z ∈ ψ.source ∧ g z ∈ K := by
    exact hs₀ _ ((show s₀ ≤ s - 1 by linarith only [hs]).trans (hw hz).1) _ (hw hz).2
  obtain ⟨hf, hftr⟩ := stripParam_transport (form := form) hu hcr isOpen_ball.uniqueDiffOn hwS
  obtain ⟨hg, hgtr⟩ := lagrangianBoundaryChart_transport form J ψ isOpen_ball.uniqueDiffOn hf
    (fun z hz ↦ (hψ z hz).1) (fun z hz ↦ (hftr z hz).1)
  have hcr' (z : ℂ) (hz : z ∈ D) : fderiv ℝ g z Complex.I = J' (g z) (fderiv ℝ g z 1) := by
    have h := (hgtr z hz).1
    change fderivWithin ℝ g D z Complex.I = J' (g z) (fderivWithin ℝ g D z 1) at h
    rwa [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] at h
  have heq (z : ℂ) (hz : z ∈ D) : e (w z) =
      boundaryChartForm form ψ (g z) ![fderiv ℝ g z 1, J' (g z) (fderiv ℝ g z 1)] := by
    have hf' : boundaryAreaDensity form f D z = e (w z) := (hftr z hz).2
    have h := hf'.symm.trans (hgtr z hz).2
    change e (w z) = boundaryChartForm form ψ (g z)
      ![fderivWithin ℝ g D z 1, fderivWithin ℝ g D z Complex.I] at h
    rwa [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz), hcr' z hz] at h
  have hgD : ContinuousOn (fun z ↦ fderiv ℝ g z 1) D :=
    (hg.fderiv_of_isOpen isOpen_ball (m := 2) (by norm_num)).continuousOn.clm_apply
      continuousOn_const
  let Q₀ := ∫ z in D', ‖fderiv ℝ g z 1‖ ^ 2
  have hQ : a * Q₀ ≤ ∫ z in Ici (s - 1) ×ˢ T, e z := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on ?_ ?_ measurableSet_ball (fun z hz ↦ ?_)).trans
      (integral_stripParam_le_tail he hen measurableSet_ball (hw.mono_left hsub))
    · exact (((hgD.norm.pow 2).mono hclose).integrableOn_compact (isCompact_closedBall _ _)
        |>.mono_set ball_subset_closedBall).const_mul _
    · have hmp := (measurePreserving_stripParam false (s, t)).restrict_image_emb
        (measurableEmbedding_stripParam false (s, t)) D'
      exact (hmp.integrable_comp_emb (measurableEmbedding_stripParam false (s, t))).mpr
        (he.mono_set (hwS.mono_left hsub).image_subset)
    · change a * ‖fderiv ℝ g z 1‖ ^ 2 ≤ e (w z)
      rw [heq z (hsub hz)]
      exact (hcoer _ (hψ z (hsub hz)).2 _).1
  have hQε : Q₀ < ε := (lt_of_mul_lt_mul_left (hQ.trans_lt hsε) ha.le)
  have hvalue := hmean (show 0 ≤ (1 / 8 : ℝ) by norm_num) (hg.mono hsub)
    (hgD.mono hclose) (fun z hz ↦ hcr' z (hsub hz)) (fun z hz ↦ (hψ z (hsub hz)).2) hQε
  have hz : (0 : ℂ) ∈ D := mem_ball_self (by norm_num)
  have hderiv : ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ N * ‖fderiv ℝ g 0 1‖ := by
    have hd : MDifferentiableAt I 𝓘(ℝ, V) (ψ : M → V) (u (w 0)) :=
      ψ.mdifferentiableAt (by simp) (hψ _ hz).1
    have hdψ : DifferentiableWithinAt ℝ (ψ ∘ u) S (w 0) :=
      (hd.comp_mdifferentiableWithinAt (w 0)
        (hu.mdifferentiableOn (by norm_num) _ (hwS hz))).differentiableWithinAt
    have h : ‖fderivWithin ℝ (ψ ∘ u) S (w 0)‖ ≤
        ‖fderivWithin ℝ g D 0‖ * ‖(stripLinear false).symm.toContinuousLinearMap‖ :=
      norm_stripParam_deriv (isOpen_ball.uniqueDiffOn _ hz) hdψ hwS
    rw [hw0, fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)] at h
    refine h.trans ?_
    have h' := ContinuousLinearMap.norm_le_of_apply_I_eq (fderiv ℝ g 0) (hcr' 0 hz)
      ((hm _ (hψ _ hz).2).trans (le_max_left m 0)) le_rfl
    rw [show N * ‖fderiv ℝ g 0 1‖ =
      ((1 + max m 0) * ‖fderiv ℝ g 0 1‖) * ‖(stripLinear false).symm.toContinuousLinearMap‖
      by dsimp [N]; ring]
    exact mul_le_mul_of_nonneg_right h' (norm_nonneg _)
  have hQ' : ‖fderiv ℝ g 0 1‖ ^ 2 ≤
      (8 / (d * a)) * ∫ z in Ici (s - 1) ×ˢ T, e z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hd ha)]
    calc
      _ = a * (d * ‖fderiv ℝ g 0 1‖ ^ 2) := by ring
      _ ≤ a * (8 * Q₀) := mul_le_mul_of_nonneg_left hvalue ha.le
      _ = 8 * (a * Q₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by norm_num)
  calc
    _ ≤ (N * ‖fderiv ℝ g 0 1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hderiv 2
    _ ≤ N ^ 2 * ((8 / (d * a)) * ∫ z in Ici (s - 1) ×ˢ T, e z) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hQ' (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (setIntegral_nonneg (measurableSet_Ici.prod measurableSet_Icc)
          (fun z hz ↦ hen z ⟨mem_univ _, hz.2⟩))

omit [FiniteDimensional ℝ E] in
/-- The two adapted half-disc estimates and the interior disc estimate give a uniform
strip mean-value bound in any smooth chart through the limiting point. -/
theorem exists_stripEnd_meanValue {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {x : M} {L₀ L₁ : Set M} {n₀ n₁ : ℕ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hx : x ∈ ψ.source)
    (χ₀ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n₀) M (BoundaryCoordinates n₀) ∞)
    (hx₀ : x ∈ χ₀.source) (hL₀ : χ₀.toOpenPartialHomeomorph.IsImage L₀ (boundaryPlane n₀))
    (hstd₀ : ∀ z ∈ χ₀.target ∩ (boundaryPlane n₀ : Set _),
      J.chartPushforward χ₀.toOpenPartialHomeomorph z = boundaryStandardComplex n₀)
    (χ₁ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n₁) M (BoundaryCoordinates n₁) ∞)
    (hx₁ : x ∈ χ₁.source) (hL₁ : χ₁.toOpenPartialHomeomorph.IsImage L₁ (boundaryPlane n₁))
    (hstd₁ : ∀ z ∈ χ₁.target ∩ (boundaryPlane n₁ : Set _),
      J.chartPushforward χ₁.toOpenPartialHomeomorph z = boundaryStandardComplex n₁)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 3 u S)
    (hcr : ∀ z ∈ S, mfderivWithin P I u S z e₂ = J (u z) (mfderivWithin P I u S z e₁))
    (hb₀ : ∀ s : ℝ, u (s, 0) ∈ L₀) (hb₁ : ∀ s : ℝ, u (s, 1) ∈ L₁)
    (hlim : Tendsto u (atTop ×ˢ 𝓟 T) (𝓝 x))
    (he : IntegrableOn (stripSymplecticAreaDensity form u) S) :
    ∃ K > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ^ 2 ≤
        K * ∫ z in Ici (s - 1) ×ˢ T, stripSymplecticAreaDensity form u z := by
  obtain ⟨A, hA, hA'⟩ := norm_sq_le_mul_of_stripEnd_boundary hJ ψ hx χ₀ hx₀ hL₀ hstd₀ false
    hu hcr hb₀ hlim he
  obtain ⟨B, _, hB'⟩ := norm_sq_le_mul_of_stripEnd_boundary hJ ψ hx χ₁ hx₁ hL₁ hstd₁ true
    hu hcr hb₁ hlim he
  obtain ⟨C, _, hC'⟩ := norm_sq_le_mul_of_stripEnd_interior hJ ψ hx hu hcr hlim he
  refine ⟨max A (max B C), hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hA', hB', hC'] with s hl hr hm
  intro t ht
  have hn : 0 ≤ ∫ z in Ici (s - 1) ×ˢ T, stripSymplecticAreaDensity form u z :=
    setIntegral_nonneg (measurableSet_Ici.prod measurableSet_Icc)
    (fun z hz ↦ stripEnd_area_nonneg hJ hcr z ⟨mem_univ _, hz.2⟩)
  by_cases h₀ : t ≤ 1 / 4
  · exact (hl t ht h₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  by_cases h₁ : 3 / 4 ≤ t
  · exact (hr t ht h₁).trans (mul_le_mul_of_nonneg_right
      ((le_max_left B C).trans (le_max_right _ _)) hn)
  · exact (hm t ⟨le_of_not_ge h₀, le_of_not_ge h₁⟩).trans (mul_le_mul_of_nonneg_right
      ((le_max_right B C).trans (le_max_right _ _)) hn)

end JainFirst
