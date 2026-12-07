module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmChartData

/-!
# Physical readouts of the retained Fredholm section

The Fredholm constructors retain a coefficient record for their exact
section, state operator and tube.  These lemmas recover the two physical
readouts required by universal surjectivity from that record.  The
parameter operator is identified by uniqueness of the derivative of the
same section; no replacement parameter map or chart is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationUniversal

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
  NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : Λ}
  {Ψ : StripW1p δ planes 4 × Λ → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}

/-- The retained state operator has the literal original native principal
and zeroth coefficients on the same completed weighted domain. -/
theorem nativeState_readout_of_coefficients
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (b : StripW1p δ planes 4) :
    L b =ᵐ[μ] fun z ↦
      (b.val z).2.1 + S.continuationPrincipalInFrame (family.data a₀) z 0 (b.val z).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame (family.data a₀) z) 0 (b.val z).1 := by
  filter_upwards [C.stateLinearization_ae b,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
  have hFnear : (fun x : E ↦ C.zeroth (a₀, C.background z, x)) =ᶠ[𝓝 (0 : E)]
      S.continuationZerothResidualInFrame (family.data a₀) z := by
    filter_upwards [isOpen_ball.mem_nhds
      (mem_ball_self S.radius_pos : (0 : E) ∈ ball 0 S.radius)] with x hx
    exact C.zeroth_native a₀ z hz x hx
  change L b z = (b.val z).2.1 + C.principal (a₀, C.background z, 0) (b.val z).2.2 +
    fderiv ℝ (fun x : E ↦ C.zeroth (a₀, C.background z, x)) 0 (b.val z).1 at hFormula
  rwa [C.principal_native a₀ z hz 0 (mem_ball_self S.radius_pos), hFnear.fderiv_eq] at hFormula

/-- The parameter block of the supplied full derivative is the literal
weighted physical parameter derivative of this same section and family. -/
theorem nativeParameter_readout_of_coefficients
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (family.data a₀) lower upper input output)
    (hMap : S.map 0 = u.map)
    (B : Λ →L[ℝ] StripLp (E := E) 4)
    (hDeriv : HasFDerivAt Ψ (L.coprod B) (0, a₀)) (a : Λ) :
    B a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
      fderiv ℝ (fun a' ↦ S.frame 0 z
        (continuationNativeResidual (family.data a') (S.map 0) z)) a₀ a := by
  obtain ⟨_, _, _, _, dParam, hParamDeriv, hParam⟩ :=
    S.nativeContinuation_relativeSection_realizes family a₀ u hMap
      C.background C.domain C.domain_open C.principal C.zeroth
      C.principal_smooth C.zeroth_smooth C.background_mem C.principal_native C.zeroth_native
  rw [← C.section_eq] at hParamDeriv
  have hInsert : HasFDerivAt (fun b : Λ ↦ ((0 : StripW1p δ planes 4), b))
      (ContinuousLinearMap.inr ℝ (StripW1p δ planes 4) Λ) a₀ :=
    hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : StripW1p δ planes 4) a₀
  have hBlock : (L.coprod B).comp (ContinuousLinearMap.inr ℝ (StripW1p δ planes 4) Λ) = B := by
    ext b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.coprod_apply, _root_.map_zero, zero_add]
    exact Filter.EventuallyEq.rfl
  have hActual : HasFDerivAt (fun b : Λ ↦ Ψ (0, b)) B a₀ := by
    simpa only [hBlock, Function.comp_def] using hDeriv.comp a₀ hInsert
  have hSame : dParam = B := hParamDeriv.unique hActual
  simpa only [hSame] using hParam a

end JainFirst.Pairwise.NativeSelectedContinuationUniversal
