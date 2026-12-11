module

public import JainFirst.Unconditional.ContinuationEquationContinuity.EquationOffset
public import JainFirst.Analysis.FiberFeatureFields
public import JainFirst.Analysis.BoundedSmoothComposition

/-! The actual nonlinear centre coefficient is a norm-continuous bounded
field when its finite-feature background varies in norm. On a locally common
compact splice window this proves continuity of the original weighted offset.
The background may be any faithful representative on the physical strip. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Analysis JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Q E Z : Type} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

/-- Bounded superposition of the actual zero-displacement coefficient. -/
def centreCoefficient (F : Z × E → E) (U : Set Z) (r : ℝ)
    (hF : ContinuousOn F (U ×ˢ ball (0 : E) r))
    (background : Q → Point →ᵇ Z) (q : Q) : Point →ᵇ E :=
  boundedOpenComposition F (U ×ˢ ball (0 : E) r) hF
    (fiberFeatureBackground (V := E) (background q))

omit [TopologicalSpace Q] in
theorem centreCoefficient_apply (F : Z × E → E) (U : Set Z) {r : ℝ}
    (hF : ContinuousOn F (U ×ˢ ball (0 : E) r))
    (background : Q → Point →ᵇ Z) (q : Q)
    (hBackground : background q ∈ boundedCompositionDomain U) (hr : 0 < r) (z : Point) :
    centreCoefficient F U r hF background q z = F (background q z, 0) := by
  rw [centreCoefficient, boundedOpenComposition_apply _ _ _
    (fiberFeatureBackground_mem_domain (background q) hBackground hr),
    fiberFeatureBackground_apply]

theorem continuousOn_centreCoefficient (F : Z × E → E) (U : Set Z) {r : ℝ}
    (hU : IsOpen U) (hr : 0 < r)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) r))
    (background : Q → Point →ᵇ Z) (N : Set Q)
    (hBackground : ContinuousOn background N)
    (hDomain : ∀ q ∈ N, background q ∈ boundedCompositionDomain U) :
    ContinuousOn (centreCoefficient F U r hF.continuousOn background) N := by
  have hBg : ContinuousOn (fun q ↦ fiberFeatureBackground (V := E) (background q)) N :=
    ((ContinuousLinearMap.inl ℝ Z E).compLeftContinuousBounded Point).continuous.comp_continuousOn
      hBackground
  exact (contDiffOn_boundedOpenComposition (hU.prod isOpen_ball) hF).continuousOn.comp hBg
    (fun q hq ↦ fiberFeatureBackground_mem_domain (background q) (hDomain q hq) hr)

/-- Norm continuity of finite-feature backgrounds and a common physical
support imply continuity of the same original exponentially weighted offset.
The offset is supplied only through its actual residual formula. -/
theorem continuousOn_coefficientOffset (δ : ℝ) {K : Set Point} (hK : IsCompact K)
    (F : Z × E → E) (U : Set Z) {r : ℝ} (hU : IsOpen U) (hr : 0 < r)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) r))
    (background : Q → Point →ᵇ Z) (offset : Q → StripLp (E := E) 4) (N : Set Q)
    (hBackground : ContinuousOn background N)
    (hDomain : ∀ q ∈ N, background q ∈ boundedCompositionDomain U)
    (hSupport : ∀ q ∈ N, ∀ z ∈ Floer.openStrip, z ∉ K → F (background q z, 0) = 0)
    (hOffset : ∀ q ∈ N, (offset q : Point → E) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • F (background q z, 0)) :
    ContinuousOn offset N := by
  let f := centreCoefficient F U r hF.continuousOn background
  have hExact (q : Q) (hq : q ∈ N) (z : Point) : f q z = F (background q z, 0) :=
    centreCoefficient_apply F U hF.continuousOn background q (hDomain q hq) hr z
  apply continuousOn_offset_of_compact_support δ hK f offset N
    (continuousOn_centreCoefficient F U hU hr hF background N hBackground hDomain)
  · intro q hq z hz hzK
    rw [hExact q hq z]
    exact hSupport q hq z hz hzK
  · intro q hq
    exact (hOffset q hq).trans (Eventually.of_forall fun z ↦ by
      change Real.exp (δ * |z.1|) • F (background q z, 0) =
        Real.exp (δ * |z.1|) • f q z
      rw [hExact q hq z])

end JainFirst.Unconditional.ContinuationEquationContinuity
