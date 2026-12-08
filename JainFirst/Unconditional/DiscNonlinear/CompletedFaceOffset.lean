module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceBackground
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceSharedOffset
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# The original weighted centre term of the completed disc-face section

The closed-support proof is on the physical preglue itself. In the actual
stationary exterior the true Floer residual vanishes by locality. The
remaining compact strip rectangle gives membership in the exact weighted
(L^4) target, without replacing the centre by a zero or moving the weight.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise NativeDiscFacePreglue NativeInterface.V2
open OrdinaryStage Analysis Pairwise.OrdinaryStagePreglue

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "hω" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

/-- The literal original residual of the actual disc-face preglue is zero
on the exterior as a germ of the stationary chord equation. -/
theorem ordinary_disc_face_residual_eq_zero_of_far
    (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {z : Point} (hz : z ∈ Floer.openStrip) (hfar : 1 / 4 < |z.1 - node|) :
    stripResidual (P.data s) (ordinaryPreglue a node hε) z = 0 := by
  apply disc_face_stripResidual_eq_zero_of_stationary_germ (P.data s) x _ hz
  have hstrip := (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : Point → ℝ))).mem_nhds hz
  have hopen : Continuous (fun w : Point ↦ |w.1 - node|) :=
    (continuous_fst.sub continuous_const).abs
  filter_upwards [hstrip, continuousAt_const.eventually_lt hopen.continuousAt hfar] with w hw hf
  exact fibrePreglue_eq_chord_of_far hω a node hε (Ioo_subset_Icc_self hw) hf.le

/-- The actual weighted offset is an element of the original (L^4)
target. All coefficients and the residual are in the same native frame. -/
theorem exists_ordinary_disc_face_exact_offset
    (a : OrdinaryFaceFibre G φ P s x upper) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {δ : ℝ} {readAxes : Dart E → Vec3}
    {T : StripProductTransport ((ordinaryDiscFaceCore a node hε).straightened readAxes)}
    (C : CoefficientSection G φ readAxes (ordinaryDiscFaceCore a node hε) T (P.data s) δ) :
    ∃ e : StripLp (E := Fibre) 4, (e : Point → Fibre) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • mixedStageCompatibleCoreSpatialZerothResidual
        G φ readAxes (ordinaryDiscFaceCore a node hε) (P.data s).complexStructure (C.background z, 0) := by
  let m := ordinaryDiscFaceCore a node hε
  let res := mixedStageCompatibleCoreSpatialZerothResidual G φ readAxes m (P.data s).complexStructure
  let g : Point → Fibre := fun z ↦ Real.exp (δ * |z.1|) • res (C.background z, 0)
  have harg : MapsTo (fun z : Point ↦ (C.background z, (0 : Fibre))) univ
      (C.domain ×ˢ ball 0 C.tube.radius) := by
    intro z _
    refine ⟨?_, mem_ball_self C.tube.radius_pos⟩
    exact C.background_mem (subset_closure (mem_range_self z))
  have hg : Continuous g := by
    have hres : Continuous (fun z : Point ↦ res (C.background z, 0)) :=
      continuousOn_univ.1 <| C.residual_smooth.continuousOn.comp
        (C.background.continuous.prodMk continuous_const).continuousOn harg
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).smul hres
  let K : Set Point := Icc (node - 1 / 4) (node + 1 / 4) ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg0 (z : Point) (hz : z ∈ Floer.openStrip) (h : z ∉ K) : g z = 0 := by
    have hfar : 1 / 4 < |z.1 - node| := by
      by_contra! hle
      have hh := abs_le.1 hle
      exact h ⟨⟨by linarith [hh.1], by linarith [hh.2]⟩, Ioo_subset_Icc_self hz⟩
    have hR : stripResidual (P.data s) (C.tube.map 0) z = 0 := by
      rw [C.map_zero, ordinaryDiscFaceCore_map]
      exact ordinary_disc_face_residual_eq_zero_of_far a node hε hz hfar
    change Real.exp (δ * |z.1|) • mixedStageCompatibleCoreSpatialZerothResidual G φ readAxes
      (ordinaryDiscFaceCore a node hε) (P.data s).complexStructure (C.background z, 0) = (0 : Fibre)
    rw [C.centreResidual_eq hz, hR, map_zero, smul_zero]
  exact exists_stripLp_of_continuous_eq_zero_outside_compact hK hg hg0

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_ordinary_disc_face_exact_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_ordinary_disc_face_exact_offset

end JainFirst.Unconditional.DiscNonlinear
