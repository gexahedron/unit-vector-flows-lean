module

public import JainFirst.Pairwise.HorizontalPlanarCaps
public import TauCeti.Geometry.Manifold.MFDeriv.Basic

@[expose] public noncomputable section

open Set Topology TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder

/-- The two original reduced curves at height zero and at longitude `-1`. -/
def surgeryEquator (u : Circle) : heightDomain × Circle :=
  (⟨0, by constructor <;> norm_num⟩, u)

def surgeryMeridian (h : heightDomain) : heightDomain × Circle := (h, -1)

@[simp] theorem surgeryEquator_height (u : Circle) : ((surgeryEquator u).1 : ℝ) = 0 := rfl

@[simp] theorem surgeryEquator_longitude (u : Circle) : (surgeryEquator u).2 = u := rfl

@[simp] theorem surgeryMeridian_height (h : heightDomain) : (surgeryMeridian h).1 = h := rfl

@[simp] theorem surgeryMeridian_longitude (h : heightDomain) : (surgeryMeridian h).2 = -1 := rfl

theorem mem_range_surgeryEquator_iff (p : heightDomain × Circle) :
    p ∈ range surgeryEquator ↔ (p.1 : ℝ) = 0 := by
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · intro h
    exact ⟨p.2, Prod.ext (Subtype.ext h.symm) rfl⟩

theorem mem_range_surgeryMeridian_iff (p : heightDomain × Circle) :
    p ∈ range surgeryMeridian ↔ p.2 = -1 := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro h
    exact ⟨p.1, Prod.ext rfl h.symm⟩

theorem surgeryEquator_isClosedEmbedding : IsClosedEmbedding surgeryEquator := by
  refine ⟨IsEmbedding.of_comp (by unfold surgeryEquator; fun_prop) continuous_snd
    (f := surgeryEquator) (g := Prod.snd) IsEmbedding.id, ?_⟩
  rw [show range surgeryEquator = {p | (p.1 : ℝ) = 0} from
    Set.ext mem_range_surgeryEquator_iff]
  exact isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const

theorem surgeryMeridian_isClosedEmbedding : IsClosedEmbedding surgeryMeridian := by
  refine ⟨IsEmbedding.of_comp (by unfold surgeryMeridian; fun_prop) continuous_fst
    (f := surgeryMeridian) (g := Prod.fst) IsEmbedding.id, ?_⟩
  rw [show range surgeryMeridian = {p | p.2 = -1} from
    Set.ext mem_range_surgeryMeridian_iff]
  exact isClosed_eq continuous_snd continuous_const

theorem surgeryEquator_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓘(ℝ).prod (𝓡 1)) ∞ surgeryEquator := by
  have hs : ContMDiff (𝓡 1) (𝓘(ℝ).prod (𝓡 1)) ∞ surgeryEquator :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) (fun u => ?_),
    surgeryEquator_isClosedEmbedding.isEmbedding⟩
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (Prod.snd : heightDomain × Circle → Circle) := contMDiff_snd
  exact mfderiv_injective_of_leftInverse (hg.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) (fun _ => rfl)

theorem surgeryMeridian_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ surgeryMeridian := by
  have hs : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod (𝓡 1)) ∞ surgeryMeridian :=
    contMDiff_id.prodMk contMDiff_const
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) (fun h => ?_),
    surgeryMeridian_isClosedEmbedding.isEmbedding⟩
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞
      (Prod.fst : heightDomain × Circle → heightDomain) := contMDiff_fst
  exact mfderiv_injective_of_leftInverse (hg.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)) (fun _ => rfl)

/-- The full exterior products before restricting them off the surgery region. -/
def equatorTraceProduct (R : ℝ) : ℝ × Circle → ℂ × (heightDomain × Circle) :=
  Prod.map (horizontalPlanarArc R (-1) horizontalTraceRotation) surgeryEquator

def meridianTraceProduct (R : ℝ) : ℝ × heightDomain → ℂ × (heightDomain × Circle) :=
  Prod.map (horizontalPlanarArc R 1 horizontalTraceRotation) surgeryMeridian

theorem equatorTraceProduct_isClosedEmbedding {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (equatorTraceProduct R) :=
  (horizontalPlanarArc_isClosedEmbedding hR _ horizontalTraceRotation_ne_zero).prodMap
    surgeryEquator_isClosedEmbedding

theorem meridianTraceProduct_isClosedEmbedding {R : ℝ} (hR : 0 < R) :
    IsClosedEmbedding (meridianTraceProduct R) :=
  (horizontalPlanarArc_isClosedEmbedding hR _ horizontalTraceRotation_ne_zero).prodMap
    surgeryMeridian_isClosedEmbedding

private theorem curve_isLagrangianEmbedding
    {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    {f : N → M} (hf : Manifold.IsSmoothEmbedding J I ∞ f)
    (hF : Module.finrank ℝ F = 1) (hE : Module.finrank ℝ E = 2) :
    hσ.IsLagrangianEmbedding J f := by
  have hiso : hσ.IsIsotropicMap J f := by
    apply SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mpr
    intro p v w
    have hd : Module.finrank ℝ (TangentSpace J p) = 1 := hF
    obtain ⟨a, _, hspan⟩ := (finrank_eq_one_iff'.mp hd)
    obtain ⟨s, rfl⟩ := hspan v
    obtain ⟨t, rfl⟩ := hspan w
    simp only [map_smul, SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
      SmoothBundleForm.eval₂_self, smul_zero]
  exact hiso.isLagrangianEmbedding_of_finrank hf (by rw [hF, hE, mul_one])

theorem equatorTraceProduct_isLagrangianEmbedding
    {σ : SmoothTwoForm (𝓘(ℝ).prod (𝓡 1)) (heightDomain × Circle)}
    (hσ : σ.IsNondegenerate) {R : ℝ} (hR : 0 < R) :
    SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding
      (hσ := (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).prod hσ)
      (𝓘(ℝ).prod (𝓡 1)) (equatorTraceProduct R) := by
  have hp := curve_isLagrangianEmbedding (SymplecticForm.isNondegenerate_constSmooth
    stdComplexSymplecticForm) (horizontalPlanarArc_isSmoothEmbedding hR (-1)
      horizontalTraceRotation_ne_zero) (by simp) Complex.finrank_real_complex
  have he := curve_isLagrangianEmbedding hσ surgeryEquator_isSmoothEmbedding
    (by simp) (by simp [Module.finrank_prod])
  exact hp.prodMap he

theorem meridianTraceProduct_isLagrangianEmbedding
    {σ : SmoothTwoForm (𝓘(ℝ).prod (𝓡 1)) (heightDomain × Circle)}
    (hσ : σ.IsNondegenerate) {R : ℝ} (hR : 0 < R) :
    SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding
      (hσ := (SymplecticForm.isNondegenerate_constSmooth stdComplexSymplecticForm).prod hσ)
      (𝓘(ℝ).prod 𝓘(ℝ)) (meridianTraceProduct R) := by
  have hp := curve_isLagrangianEmbedding (SymplecticForm.isNondegenerate_constSmooth
    stdComplexSymplecticForm) (horizontalPlanarArc_isSmoothEmbedding hR 1
      horizontalTraceRotation_ne_zero) (by simp) Complex.finrank_real_complex
  have hm := curve_isLagrangianEmbedding hσ surgeryMeridian_isSmoothEmbedding
    (by simp) (by simp [Module.finrank_prod])
  exact hp.prodMap hm

end JainFirst.Pairwise.GraphTrace
