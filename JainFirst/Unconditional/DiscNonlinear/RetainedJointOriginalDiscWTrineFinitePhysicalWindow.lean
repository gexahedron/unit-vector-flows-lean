module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceFiniteCoefficientWindow
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledCompactBackgroundAt
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePhysicalCoefficientReadback

/-! The actual local-S coefficient row in the same W. Its compact
support is supplied by the original finite tagged construction, not
by choosing a different frame or a different solution. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Tag" => RetainedOriginalTrineDiscCarrier F aL
local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "Bkg" => (ℝ × TrineSpatialJetFeatures)
local notation "Input" => (Bkg × E₃)
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "b₀[" j "]" => TrineFace.preglue j.2.2 0 (one_pos : (0:ℝ)<1)

/-- The paper-facing window directly from the existing original fixed
compact background. No closure of a newly reconstructed feature stream
and no copy of the measured equation enter this proof. -/
theorem RetainedJointOriginalDiscW.exists_trine_finite_physical_coefficient_window
    (W : RetainedJointOriginalDiscW P δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
    (hW : W.PhysicalDomains) {r : ℝ} (hrW : r < W.radius) (j : Tag) :
    ∃ R : ActualFiniteFaceCoefficientWindow r (trineFixedPhysicalPrincipal j)
        (trineFixedPhysicalZeroth j),
      R.openBackground ×ˢ ball (0:E₃) r ⊆ trineFixedPhysicalDomain j ∧
      ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        MapsTo (trineActualScaledBackground W j node ε hε) Floer.closedStrip R.compactBackground := by
  obtain ⟨K,hK,hUsed⟩ := W.exists_actual_trine_scaled_compact_background_at hεL hπ hW j
  let Ω := trineFixedPhysicalDomain j
  have hΩ : IsOpen Ω := trineFixedPhysicalDomain_isOpen j
  let : ProperSpace E₃ := FiniteDimensional.proper ℝ E₃
  have hB : IsCompact (closedBall (0:E₃) r) := isCompact_closedBall _ _
  have hD : K ×ˢ closedBall (0:E₃) r ⊆ Ω := by
    intro p hp
    exact (hUsed 0 1 (one_pos : (0:ℝ)<1) le_rfl).2
      ⟨hp.1,closedBall_subset_ball hrW hp.2⟩
  obtain ⟨U,V₀,hU,_,hKU,hV,hUV⟩ := generalized_tube_lemma hK hB hΩ hD
  have hUV' : U ×ˢ ball (0:E₃) r ⊆ Ω :=
    fun _ hp ↦ hUV ⟨hp.1,hV (ball_subset_closedBall hp.2)⟩
  have hG : ContDiffOn ℝ ∞ (trineFixedPhysicalPrincipal j) Ω :=
    contDiffOn_scaledTrineFacePrincipal (b₀[j]) (F.data aL)
  have hZ : ContDiffOn ℝ ∞ (trineFixedPhysicalZeroth j) Ω :=
    contDiffOn_scaledTrineFaceZeroth (b₀[j]) (F.data aL)
  exact ⟨⟨K,U,hK,hU,hKU,hG.mono hUV',hZ.mono hUV'⟩,hUV',
    fun node ε hε hε₁ ↦ (hUsed node ε hε hε₁).1⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_trine_finite_physical_coefficient_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_trine_finite_physical_coefficient_window

end JainFirst.Unconditional.DiscNonlinear
