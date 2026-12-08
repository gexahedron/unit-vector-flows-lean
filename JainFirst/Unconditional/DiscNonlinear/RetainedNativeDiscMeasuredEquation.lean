module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredOperator
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalMeasuredJets

/-! Exact original Hamiltonian-corrected weak equation on every
regional state of the same measured section. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 70000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "Xε" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "μa" => faceConformalMeasure side node ε
local notation "a" => faceSourceFactor side node ε

/-- The original Hamiltonian-corrected equation on every completed state
in the measured region. The two displayed derivatives are the actual
a∂s and a∂t slots. The same physical value enters both coefficients; only
the zero-order term is multiplied by a in this measured formula. -/
theorem equation_ae_actual_scaled_slots {b : Xε} (hb : b ∈ Q.region) :
    (Q.equation b : Point → E) =ᵐ[μa] fun z ↦
      ((Q.measuredJets b) z).2.1 +
        Q.native.tube.pairPrincipalInFrame A z (Q.readValue b z) ((Q.measuredJets b) z).2.2 +
        a z • (Real.exp (δ * |z.1|) •
          Q.native.tube.pairZerothResidualInFrame A z (Q.readValue b z)) := by
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node Q.scale_pos]
    exact withDensity_absolutelyContinuous _ _
  have hw := (Q.native.weak_section (Q.sourceEquiv.symm b) hb).filter_mono hAC.ae_le
  have he := faceMeasuredResidualEquiv_ae side node Q.scale_pos
    (Q.native.chart.sectionMap (Q.sourceEquiv.symm b))
  change (Q.equation b : Point → E) =ᵐ[μa] _ at he
  have hJet := faceConformalMeasuredJetReadback_ae side node Q.scale_pos δ Q.native.chart.planes
    (Q.sourceEquiv.symm b)
  change (Q.measuredJets (Q.sourceEquiv (Q.sourceEquiv.symm b)) : Point → E × E × E) =ᵐ[μa] _ at hJet
  rw [Q.sourceEquiv.apply_symm_apply b] at hJet
  filter_upwards [he, hw, hJet] with z hz hOld hJ
  rw [hz, hOld, hJ]
  simp only [readValue, smul_add, map_smul]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_ae_actual_scaled_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equation_ae_actual_scaled_slots

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection
