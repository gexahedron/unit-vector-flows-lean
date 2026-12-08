module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSectionOrdinaryUniformRadius
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscFiniteCarrier
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscFiniteMin
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryActualTransportChoice

/-! One retained W at the actual ordinary datum Q=P(s): complete original
carrier, a single fixed family of actual smooth transports, and one truly
common native radius for its completed sections. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Analysis OrdinaryStage SelectedWeight
open _root_.JainFirst.Pairwise.OrdinaryStagePreglue

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E) (δ : ℝ)

local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Aₓ" => retainedNativeDiscAxes G φ axes εL s
local notation "C" => RetainedOrdinaryDiscCarrier P s

/-- Face geometry and the original completed section are chosen together
once, with the same retained T for all calls to Q's PDE and derivative. -/
structure RetainedOrdinaryStageFaceRows where
  radius : ℝ
  radius_pos : 0 < radius
  frameBound : ℝ
  frameBound_pos : 0 < frameBound
  frames : ∀ c : C, RetainedOrdinaryDiscActualTransport c.2.2
  rows : ∀ (c : C) (node ε : ℝ) (hε : 0 < ε),
    {Q : RetainedNativeDiscSection (P.data s) c.1 B₀ (nativeStageBrane s)
        (ordinaryPreglue c.2.2 node hε) δ //
      Q.tube.radius = radius ∧
      Q.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ Aₓ
        (ordinaryDiscFaceCore c.2.2 node hε) ((frames c).transport node ε hε) ∧
      Q.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ Aₓ
        (ordinaryDiscFaceCore c.2.2 node hε) ((frames c).transport node ε hε) ∧
      ∀ b ∈ Q.chart.region, ∀ z ∈ Floer.closedStrip,
        ∀ (v : TangentSpace Iₛ (stripMap (Q.chart.map b) z)),
          ‖Q.chart.frame b z v‖ ≤ frameBound * ‖tangentSpaceCastModel Iₛ (stripMap (Q.chart.map b) z) v‖ ∧
          ‖tangentSpaceCastModel Iₛ (stripMap (Q.chart.map b) z) v‖ ≤ frameBound * ‖Q.chart.frame b z v‖}

variable {P s δ}

/-- Construct the actual ordinary W with the complete P(s) face carrier,
including the empty stage, keeping one prescribed radius in every row. -/
theorem exists_retainedOrdinaryStageFaceRows_below_cap (hw : StageWeight G φ P δ) :
    ∃ cap > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ cap →
      ∃ W : RetainedOrdinaryStageFaceRows P s δ, W.radius = r := by
  classical
  have := finite_retainedOrdinaryDiscCarrier P s
  let := Fintype.ofFinite C
  let T (c : C) : RetainedOrdinaryDiscActualTransport c.2.2 :=
    Classical.choice (exists_retained_ordinaryDiscActualTransport c.2.2 hw)
  have hCap (c : C) := exists_retained_ordinary_disc_section_common_native_radius c.2.2 hw
  choose r₀ hr₀ B hB hRows using hCap
  obtain ⟨cap, hCapPos, hCapLe⟩ := exists_finite_retainedDisc_common_radius one_pos r₀ hr₀
  let Bound := 1 + ∑ c : C, B c
  have hBound : 0 < Bound := by
    have hSum : 0 ≤ ∑ c : C, B c := Finset.sum_nonneg (fun i _ ↦ (hB i).le)
    dsimp [Bound]
    linarith
  have hBi (c : C) : B c ≤ Bound := by
    have hSum : B c ≤ ∑ c : C, B c :=
      Finset.single_le_sum (fun i _ ↦ (hB i).le) (Finset.mem_univ c)
    dsimp [Bound]
    linarith
  refine ⟨cap, hCapPos, fun r hr hrLe ↦ ?_⟩
  refine ⟨⟨r, hr, Bound, hBound, T, fun c node ε hε ↦ Classical.indefiniteDescription _ ?_⟩, rfl⟩
  obtain ⟨Q, hR, hP, hTube, hQ⟩ := hRows c r hr (hrLe.trans (hCapLe c))
    node ε hε ((T c).transport node ε hε)
  refine ⟨Q, hR, hP, hTube, fun b hb z hz v ↦ ?_⟩
  obtain ⟨hF, hI⟩ := hQ b hb z hz v
  exact ⟨hF.trans (mul_le_mul_of_nonneg_right (hBi c) (norm_nonneg _)),
    hI.trans (mul_le_mul_of_nonneg_right (hBi c) (norm_nonneg _))⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retainedOrdinaryStageFaceRows_below_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedOrdinaryStageFaceRows_below_cap

end JainFirst.Unconditional.DiscNonlinear
