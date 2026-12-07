module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmExactTimeReference
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedTailActualDefect
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile

/-! Assemble a covariant patch from the exact selected weighted section,
its full actual end feature, its actual trace projections, and
invertibility of that literal physical end operator. Both directions
now have decay derived from the genuine nonzero-potential comparison. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8900000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "Endo" => (E →L[ℝ] E)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict openStrip : Measure Point)

namespace ContinuationSectionCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : HilbertParameters}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}

theorem exists_actualSignedEndFrame_with_covariantDefect
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (positive : Bool) {r : ℝ} (hr : 0 < r)
    (β : ℝ → Z) (hβ : ContDiffOn ℝ ∞ β Width)
    {B : ℝ} (hB : 0 ≤ B)
    (hTail : ∀ᶠ s in tail positive, ∀ t ∈ Width, ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|))
    (Q : Bool → ℝ → Submodule ℝ E)
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hP : ∀ b s, (Proj b s).range = planes b s)
    (hQ : ∀ b s, (ProjEnd b).range = Q b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ b v, ProjEnd b (ProjEnd b v) = ProjEnd b v)
    (hRate : ∀ b, ∃ A > (0 : ℝ), ∀ᶠ s in tail positive,
      ‖Proj b s - ProjEnd b‖ + ‖deriv (Proj b) s‖ ≤ A * Real.exp (-r * |s|))
    (hInv : ∀ M₀ : Lp (Jet →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ q : Jet, M₀ z q = q.2.1 + C.principal (a₀, β z.2, 0) q.2.2 +
          fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β z.2, x)) 0 q.1) →
      (stripJetOperator 0 Q 4 (stripDirectionalSymbol M₀ (if positive then δ else -δ))).IsInvertible) :
    ∃ F : SignedContinuationTimeEndFrame positive (if positive then δ else -δ) r planes C.statePrincipal,
      ∃ B' ≥ (0 : ℝ), ∀ z ∈ ({z | F.depth < signedStripTailLength (!positive) z} ∩ openStrip),
        ‖stripFibreCRCorrection F.intoModel F.principal C.statePotential F.potential z‖ ≤
          B' * Real.exp (-r * |z.1|) ∧
        ‖stripFibreCRCorrection F.outOfModel C.statePrincipal F.potential C.statePotential z‖ ≤
          B' * Real.exp (-r * |z.1|) := by
  let J₀ (t : ℝ) := C.principal (a₀,β t,0)
  let Z₀ (t : ℝ) := fderiv ℝ (fun x : E ↦ C.zeroth (a₀,β t,x)) 0
  let μ (s : ℝ) := Real.exp (-r * |s|)
  have hμ : Tendsto μ (tail positive) (𝓝 0) := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  obtain ⟨hJ₀,hZ₀,⟨A,hA,hCoeff⟩,M₀,Jb,Zb,hJb,hZb,hB₀,hM⟩ :=
    C.exactTimeReference positive β hβ hμ hB hTail
  obtain ⟨Jmax,Zmax,hJm,hZm,hBounds⟩ := C.exists_stateCoefficient_bound
  have hWidth : MapsTo (Prod.snd : Point → ℝ) openStrip Width := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hPos : ContinuousOn C.statePrincipal openStrip :=
    C.statePrincipal_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hJ : ContinuousOn (J₀ ∘ Prod.snd) openStrip :=
    hJ₀.continuousOn.comp continuous_snd.continuousOn hWidth
  have hZ : ContinuousOn (Z₀ ∘ Prod.snd) openStrip :=
    hZ₀.continuousOn.comp continuous_snd.continuousOn hWidth
  have hCoeffJ (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖C.statePrincipal (s,t) - J₀ t‖ ≤ ε := by
    have H := hμ.const_mul A
    rw [mul_zero] at H
    filter_upwards [hCoeff,H.eventually (Iic_mem_nhds hε)] with s hS he t ht
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hS t (Ioo_subset_Icc_self ht))).trans he
  have hZRate : ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1, ‖C.statePotential (s,t) - Z₀ t‖ ≤ A * μ s := by
    filter_upwards [hCoeff] with s hS t ht
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hS t (Ioo_subset_Icc_self ht))
  obtain ⟨depth,hDepth⟩ := exists_cobordismFixedBoundary_depth_of_eventually positive _ hZRate
  obtain ⟨F,_,hFZ,hFdepth⟩ := exists_signedContinuationTimeEndFrame positive (if positive then δ else -δ)
    depth hr planes Q C.statePrincipal (J₀ ∘ Prod.snd) (Z₀ ∘ Prod.snd) Proj ProjEnd hP hQ hPi hQi hProj hRate
    hPos hJ hZ ⟨Jmax,hJm,fun z _ ↦ (hBounds z).1⟩ ⟨Jb,hJb,fun z hz ↦ (hB₀ z.2 (hWidth hz)).1⟩
    hCoeffJ M₀ hM (hInv M₀ hM)
  refine ⟨F,F.covariantDefect_of_actualPotential C.statePotential
    ⟨Jmax,hJm,fun z _ ↦ (hBounds z).1⟩ ⟨Zmax,hZm,fun z _ ↦ (hBounds z).2⟩
    ⟨Zb,hZb,fun z hz ↦ ?_⟩ hA (fun z hz ↦ ?_)⟩
  · rw [hFZ]
    exact (hB₀ z.2 (hWidth hz)).2
  · rw [hFZ]
    exact hDepth z (hFdepth.trans_lt hz.1) z.2 hz.2

end ContinuationSectionCoefficients
end JainFirst.Pairwise.NativeSelectedContinuationFredholm
