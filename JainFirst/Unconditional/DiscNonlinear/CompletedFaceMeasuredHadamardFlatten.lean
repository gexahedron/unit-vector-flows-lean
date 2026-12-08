module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredHadamard

/-! Flatten the genuine nonlinear measured equation in the literal
positive-scale target isometry. This is a same-row identity on the
original regional source; it does not replace the derivative at a
general state by the centre derivative or construct a scale gauge. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

namespace TrineFace

/-- The literal forward density isometry acts on every target vector
by the same inverse positive square-root field; no support assumption. -/
theorem faceConformalLpIsometry_ae_measureRoot
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : Lp V 4 (faceConformalMeasure side node ε)) :
    ((faceConformalLpIsometry side node hε u : StripLp (E := V) 4) : Point → V)
      =ᵐ[ν] fun z ↦ faceMeasureRoot side node ε z • u z := by
  have hw : AEStronglyMeasurable (faceMeasureRoot side node ε) ν :=
    ((faceSqrtFactor_continuous side node hε).inv₀
      (fun z ↦ (faceSqrtFactor_pos side node hε z).ne')).aestronglyMeasurable
  have h₀ : ∀ᵐ z ∂ν, faceMeasureRoot side node ε z ≠ 0 :=
    Eventually.of_forall fun z ↦ inv_ne_zero (faceSqrtFactor_pos side node hε z).ne'
  exact weightLpEquiv_ae (K := ℝ) (V := V) (μ := ν) (p := 4)
    (w := faceMeasureRoot side node ε) (by norm_num) hw h₀ u

/-- For positive scale, the flat and physical conformal measures
have exactly the same null sets. Here only this direction is needed. -/
private theorem flat_ac_faceConformal (side : Bool) (node : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ν ≪ faceConformalMeasure side node ε := by
  rw [faceConformalMeasure_exact side node hε]
  apply withDensity_absolutelyContinuous'
  · exact (ENNReal.continuous_ofReal.comp
      ((contDiff_conformalDensity hε).continuous.comp
        (sideCoordinate_contDiff side node).continuous)).aemeasurable
  · exact Eventually.of_forall fun z ↦
      (ENNReal.ofReal_pos.2 (conformalDensity_pos hε (sideCoordinate side node z))).ne'

end TrineFace

namespace ConformalRetainedDiscSection

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε

/-- The published measured Hadamard formula in the exact flat target.
The scalar density factor on the output is the same on all three
native source slots. Keep the transported, generally nonzero centre. -/
theorem equation_ae_flattened_factored_actual_coefficients
    (bg : Point → Z) (U : Set Z) (hU : IsOpen U)
    (hBg : ∀ᵐ z ∂μa, bg z ∈ U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 Q.native.tube.radius))
    (hEq : ∀ b ∈ Q.region, (Q.equation b : Point → E) =ᵐ[μa] fun z ↦
      (Q.measuredJets b z).2.1 + G (bg z,Q.readValue b z) (Q.measuredJets b z).2.2 +
        Real.exp (δ * |z.1|) • F (bg z,Q.readValue b z))
    {b : X} (hb : b ∈ Q.region) :
    ((faceConformalLpIsometry side node Q.scale_pos (Q.equation b) :
      StripLp (E := E) 4) : Point → E) =ᵐ[ν] fun z ↦
      faceConformalLpIsometry side node Q.scale_pos (Q.equation 0) z +
      (b.val z).2.1 + G (bg z,Q.readValue b z) (b.val z).2.2 +
        fiberHadamardFactor F (bg z,Q.readValue b z) (b.val z).1 := by
  have hFact := Q.equation_ae_factored_actual_coefficients bg U hU hBg G F hF hEq hb
  have hFlat := hFact.filter_mono (flat_ac_faceConformal side node Q.scale_pos).ae_le
  have hY := faceConformalLpIsometry_ae_measureRoot side node Q.scale_pos (Q.equation b)
  have hO := faceConformalLpIsometry_ae_measureRoot side node Q.scale_pos (Q.equation 0)
  have hJ := faceConformalLpIsometry_ae_measureRoot side node Q.scale_pos (Q.measuredJets b)
  have he : faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos
      (Q.measuredJets b) = b.val :=
    (faceConformalLpIsometry (E := E × E × E) side node Q.scale_pos).apply_symm_apply _
  rw [he] at hJ
  filter_upwards [hY,hO,hJ,hFlat] with z hy ho hj hf
  let k := faceMeasureRoot side node ε z
  have h0 : (b.val z).1 = k • (Q.measuredJets b z).1 := congrArg Prod.fst hj
  have hs : (b.val z).2.1 = k • (Q.measuredJets b z).2.1 :=
    congrArg (fun p : E × E × E ↦ p.2.1) hj
  have ht : (b.val z).2.2 = k • (Q.measuredJets b z).2.2 :=
    congrArg (fun p : E × E × E ↦ p.2.2) hj
  rw [hy,hf,ho,h0,hs,ht]
  simp only [smul_add,map_smul,k]

end ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.faceConformalLpIsometry_ae_measureRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TrineFace.faceConformalLpIsometry_ae_measureRoot

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_ae_flattened_factored_actual_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConformalRetainedDiscSection.equation_ae_flattened_factored_actual_coefficients

end JainFirst.Unconditional.DiscNonlinear
