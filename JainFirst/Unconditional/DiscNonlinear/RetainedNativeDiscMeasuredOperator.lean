module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
import all JainFirst.NativeInterface.V2.Strips

/-! Actual differentiability and exact physical core readback of the
same native section in its chosen measured fixed-scale coordinates. -/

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

theorem region_open : IsOpen Q.region := by
  obtain ⟨_, _, _, _, h, _⟩ := Q.native.realized
  exact h.preimage Q.sourceEquiv.symm.continuous

theorem core_subset_region : Q.core ⊆ Q.region := by
  obtain ⟨_, _, _, _, _, h, _⟩ := Q.native.realized
  exact fun _ hb ↦ h hb

theorem region_subset_closure_core : Q.region ⊆ closure Q.core := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := Q.native.realized
  intro b hb
  change b ∈ closure (Q.sourceEquiv.symm.toHomeomorph ⁻¹' Q.native.chart.core)
  rw [← Q.sourceEquiv.symm.toHomeomorph.preimage_closure]
  exact h hb

theorem zero_mem_region : 0 ∈ Q.region :=
  Q.core_subset_region Q.zero_mem_core

theorem equation_smooth : ContDiffOn ℝ ∞ Q.equation Q.region := by
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := Q.native.realized
  exact Q.targetEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
    (h.comp Q.sourceEquiv.symm.toContinuousLinearMap.contDiff.contDiffOn (fun _ hz ↦ hz))

/-- The actual zero derivative of the fixed-scale measured section is
the conjugate of the actual native derivative at the same preglue. -/
theorem equation_hasFDerivAt_zero : HasFDerivAt Q.equation Q.derivative 0 := by
  have hNative : HasFDerivAt Q.native.chart.sectionMap Q.native.linearization
      (Q.sourceEquiv.symm (0 : Xε)) := by
    simpa only [map_zero] using Q.native.linearization_eq
  have hD := hNative.comp (0 : Xε) Q.sourceEquiv.symm.toContinuousLinearMap.hasFDerivAt
  exact Q.targetEquiv.toContinuousLinearMap.hasFDerivAt.comp 0 hD

/-- On smooth core states the measured equation reads the very same
original physical Floer residual in the very same tangent frame, with the
prescribed conformal source factor. -/
theorem equation_core_ae_actual_physical {b : Xε} (hb : b ∈ Q.core) :
    (Q.equation b : Point → E) =ᵐ[μa] fun z ↦
      a z • (Real.exp (δ * |z.1|) • Q.frame b z (stripResidual A (Q.map b) z)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hPhys, _⟩ := Q.native.realized
  have hAC : μa ≪ μ := by
    rw [faceConformalMeasure_exact side node Q.scale_pos]
    exact withDensity_absolutelyContinuous _ _
  have hPhys₀ := ((hPhys (Q.sourceEquiv.symm b) hb).2).filter_mono hAC.ae_le
  have hMeas := faceMeasuredResidualEquiv_ae side node Q.scale_pos
    (Q.native.chart.sectionMap (Q.sourceEquiv.symm b))
  change (Q.equation b : Point → E) =ᵐ[μa] _ at hMeas
  filter_upwards [hMeas, hPhys₀] with z hm hp
  exact hm.trans (congrArg (fun v : E ↦ a z • v) hp)

/-- Passing to the true measured target creates or discards no zeros of
the original same retained section. -/
theorem equation_eq_zero_iff_native (b : Xε) :
    Q.equation b = 0 ↔ Q.native.chart.sectionMap (Q.sourceEquiv.symm b) = 0 := by
  change Q.targetEquiv (Q.native.chart.sectionMap (Q.sourceEquiv.symm b)) = 0 ↔ _
  constructor
  · intro h
    exact Q.targetEquiv.injective (h.trans (map_zero Q.targetEquiv).symm)
  · intro h
    rw [h, map_zero]

/-- The outward measured target transport is contractive for the literal
factor `0 < a ≤ 1`. This gives no bound on transport of the source or on
the inverse transport as the gluing scale tends to zero. -/
theorem targetEquiv_norm_le (u : StripLp (E := E) 4) :
    ‖Q.targetEquiv u‖ ≤ ‖u‖ := by
  let k := faceSqrtFactor side node ε
  let e := faceTargetLpEquiv (E := E) (faceSqrtFactor_continuous side node Q.scale_pos)
    (faceSqrtFactor_lower_pos Q.scale_pos)
    (fun z ↦ (faceSqrtFactor_bounds side node Q.scale_pos z).1)
    (fun z ↦ (faceSqrtFactor_bounds side node Q.scale_pos z).2)
  have he : e u =ᵐ[μ] fun z ↦ k z • u z := faceTargetLpEquiv_ae _ _ _ _ u
  have h : ∀ᵐ z ∂μ, ‖(e u) z‖ ≤ 1 * ‖u z‖ := by
    filter_upwards [he] with z hz
    rw [hz, norm_smul, Real.norm_of_nonneg (faceSqrtFactor_pos side node Q.scale_pos z).le]
    exact mul_le_mul_of_nonneg_right (faceSqrtFactor_bounds side node Q.scale_pos z).2
      (norm_nonneg (u z))
  change ‖(faceConformalLpIsometry side node Q.scale_pos).symm (e u)‖ ≤ ‖u‖
  rw [(faceConformalLpIsometry side node Q.scale_pos).symm.norm_map]
  simpa only [one_mul] using Lp.norm_le_mul_norm_of_ae_le_mul h

theorem equation_zero_norm_le_native :
    ‖Q.equation 0‖ ≤ ‖Q.native.chart.sectionMap 0‖ := by
  simpa only [equation, map_zero] using Q.targetEquiv_norm_le (Q.native.chart.sectionMap 0)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_hasFDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equation_hasFDerivAt_zero

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_core_ae_actual_physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equation_core_ae_actual_physical

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.equation_zero_norm_le_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms equation_zero_norm_le_native

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection
