module

public import JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests
public import JainFirst.Native.StripAnalysis.RelativeCompanionComplexWindow
import all JainFirst.Floer.V4.PairExistence.SpatialLinearizationInteriorTests
import all JainFirst.Native.StripAnalysis.WeightedComplexTests
import TauCeti.Analysis.Fredholm.Basic

/-! Companion-field surjectivity for the derivative of the actual spatial section. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BigOperators BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block.F3 JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z A ι : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Ω" => openComplexStrip
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ν" => (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The state operator is the original completed spatial derivative. Its interior
Cauchy--Riemann tests are constructed from that operator, and the same Hilbert
parameter derivative is transported through the measure-preserving target
isometry. Thus the companion criterion concludes surjectivity in the original
weighted target, without an additional interior-test hypothesis. -/
theorem spatialLinearization_companionHilbert_surjective
    (S : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hBackground : background ∈ boundedCompositionDomain U)
    (hSmooth : ContDiffOn ℝ ∞ background openStrip)
    (hJ : ∀ w ∈ openStrip, (G (background w, 0)).comp (G (background w, 0)) =
      -ContinuousLinearMap.id ℝ E)
    (hFred : (S.spatialLinearization background U hU G F hG hF).IsFredholm)
    (B : HilbertParameters →L[ℝ] StripLp (E := E) 4)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (K : Compacts (ℝ × A)) (i₀ : ι) (u : ι → C(ℂ, ℝ × A))
    (R : ι → Point → (A →L[ℝ] A) →L[ℝ] E)
    (hR : ∀ i, ContinuousOn (R i) closedStrip)
    (hTail : ∀ i w, w ∈ openStrip → R₀ ≤ |w.1| → R i w = 0)
    (T : HilbertParameters →L[ℝ] HilbertParameters) (hT : Surjective T)
    (hB : ∀ a : HilbertParameters, B a =ᵐ[μ] fun w ↦ Real.exp (δ * |w.1|) •
      (∑ i, R i w (smoothAmbientHilbertMap K (T a)
        (u i (Complex.equivRealProdCLM.symm w)))))
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hFree : ∀ z ∈ W, u i₀ z ∈ interior (K : Set (ℝ × A)) ∧ |z.re| ≤ R₀ ∧
      Surjective (R i₀ (z.re, z.im)))
    (hInj : ∀ z ∈ W, (𝓝 (u i₀ z)).comap (u i₀) ≤ 𝓝 z)
    (hSeparate : ∀ z ∈ W, ∃ N ∈ 𝓝 (u i₀ z),
      ∀ i, i ≠ i₀ → ∀ w ∈ Ω, u i w ∉ N) :
    Surjective ((S.spatialLinearization background U hU G F hG hF).coprod B) := by
  let e := (nativeComplexStripLpEquiv (V := E) 4).toContinuousLinearEquiv
  let L := S.spatialLinearization background U hU G F hG hF
  let Lc := e.toContinuousLinearMap.comp L
  let Bc := e.toContinuousLinearMap.comp B
  obtain ⟨Jcr, Scr, hJcr, hScr, hJsq, htest⟩ :=
    S.spatialLinearization_interiorTests background U hU G F hG hF
      hBackground hSmooth hJ
  have hLc : Lc.IsFredholm := e.isFredholm.comp hFred
  have hBc (a : HilbertParameters) : Bc a =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.re|) •
        (∑ i, R i (z.re, z.im) (smoothAmbientHilbertMap K (T a) (u i z))) := by
    have hpull := measurePreserving_nativeComplex.quasiMeasurePreserving.ae_eq_comp (hB a)
    filter_upwards [nativeComplexStripLpEquiv_ae 4 (B a), hpull] with z heq hb
    change e (B a) z = _
    have heq' : e (B a) z = B a (z.re, z.im) := by
      simpa only [e, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using heq
    rw [heq']
    change B a (z.re, z.im) = Real.exp (δ * |z.re|) •
      (∑ i, R i (z.re, z.im) (smoothAmbientHilbertMap K (T a)
        (u i (Complex.equivRealProdCLM.symm (z.re, z.im))))) at hb
    simpa only [Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using hb
  have hOnto := surjective_stripWeightedUniversal_of_companionHilbertWindow
    Lc Bc hLc δ hR₀ (hJcr.of_le (by simp)) (hScr.of_le (by simp)) hJsq htest
    K i₀ u R hR hTail T hT hBc hW hWne hWΩ hFree hInj hSeparate
  intro y
  obtain ⟨q, hq⟩ := hOnto (e y)
  refine ⟨q, e.injective ?_⟩
  change e (L q.1 + B q.2) = e y
  rw [map_add]
  exact hq

end JainFirst.NativeInterface.V2.SpatialStripTube
