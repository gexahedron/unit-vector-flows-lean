module

public import JainFirst.Unconditional.DiscEquationContinuity.TrineLiteral
public import JainFirst.Unconditional.DiscEquationContinuity.Generic

/-!
# C1 scale continuity of the exact retained local-S disc equation

Every local-S face of the original W uses its already retained positive-scale
source and target maps. The physical coefficient and centre identifications
supply one Banach model, hence a fixed state ball on a positive scale window.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscEquationContinuity

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear DiscScaleFrames
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open _root_.JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL)
  (node : ℝ) (hδ : 0 ≤ δ) (hεL : 0 < εL) (hπ : εL < Real.pi)
  (a₀ : Ioi (0 : ℝ))

local notation "Point" => ℝ × ℝ
local notation "Fibre" => TrineArcFibre
local notation "Bkg" => ℝ × TrineSpatialJetFeatures
local notation "side" => j.2.1
local notation "D" => DiscScaleFrames.trineFrames W hδ hεL hπ j.1 side j.2.2 node a₀
local notation "X" => FaceConformalW1p side node a₀.val δ
  (W.trineMeasured j.1 side j.2.2 node a₀.val a₀.property).native.chart.planes
local notation "Params" => RestoredBanachParameter X Bkg Fibre
local notation "Pos" => Ioi (0 : ℝ)

local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre
local instance : ProperSpace Bkg := FiniteDimensional.proper ℝ Bkg

/-- The full original local-S residual is uniformly C1 in the positive
scale parameter on one actual fixed-source ball, in the flat target. -/
theorem exists_trineUniformC1Flat (hW : W.PhysicalDomains) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set (D).gauge.neighborhood),
      IsOpen N ∧ (⟨a₀,(D).gauge.base_mem⟩ : (D).gauge.neighborhood) ∈ N ∧
      (∀ a ∈ N, MapsTo ((D).source a) (ball (0 : X) ρ)
        (W.trineMeasured j.1 side j.2.2 node a.val.val a.val.property).region) ∧
      (∀ a ∈ N, ∀ v ∈ ball (0 : X) ρ, ContDiffAt ℝ ∞ (flatEquation D a) v) ∧
      UniformStateC1On (flatEquation D) N ρ := by
  obtain ⟨U,K,Y,O,N₀,hU,hK,hKU,hCylinder,hY,hYK,hO,hN₀,haN₀,hReadY,hReadO⟩ :=
    exists_trineLocalCoefficientData W j node hεL hπ hW a₀
  let p := trineRestoredParameter W j node hδ hεL hπ a₀ Y O
  have hp : Continuous p :=
    continuous_trineRestoredParameter W j node hδ hεL hπ a₀ Y O hY hO
  let q₀ : (D).gauge.neighborhood := ⟨a₀,(D).gauge.base_mem⟩
  have hBg : Y a₀ ∈ boundedCompositionDomain U :=
    (closure_minimal (Set.range_subset_iff.mpr (hYK a₀)) hK.isClosed).trans hKU
  have hp₀ : (p q₀,0) ∈ restoredParameterDomain U W.radius := by
    change spatialGluingParameterPair (Y a₀) (valueReader D q₀ 0) ∈
      boundedCompositionDomain (U ×ˢ ball (0 : Fibre) W.radius)
    rw [map_zero]
    exact spatialGluingParameterPair_mem_domain hBg (mem_ball_self W.radius_pos)
  obtain ⟨B,hB,ρ₀,hρ₀,J,hJ,haJ,hBounds⟩ := (D).exists_local_window
  let N₁ : Set (D).gauge.neighborhood := Subtype.val ⁻¹' N₀ ∩ J
  have hN₁ : IsOpen N₁ := (hN₀.preimage continuous_subtype_val).inter hJ
  have hq₀ : q₀ ∈ N₁ := ⟨haN₀,haJ⟩
  have hRegion (a : (D).gauge.neighborhood) (ha : a ∈ N₁) (v : X)
      (hv : v ∈ ball (0 : X) ρ₀) :
      (D).source a v ∈
        (W.trineMeasured j.1 side j.2.2 node a.val.val a.val.property).region :=
    (hBounds a ha.2).2.2 v (ball_subset_closedBall hv)
  let g := trineFixedPhysicalPrincipal j
  let f := trineFixedPhysicalZeroth j
  have hg := (trineFixedCoefficients_contDiff j).1.mono hCylinder
  have hf := (trineFixedCoefficients_contDiff j).2.mono hCylinder
  have hh := contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : Fibre) W.radius)
    (mem_ball_self W.radius_pos) hf
  have hEq (a : (D).gauge.neighborhood) (ha : a ∈ N₁) (v : X)
      (hv : v ∈ ball (0 : X) ρ₀) (hd : (p a,v) ∈ restoredParameterDomain U W.radius) :
      flatEquation D a v = restoredBanachEquation g (fiberHadamardFactor f) U W.radius
        hg.continuousOn hh.continuousOn (p a,v) :=
    trineEquation_eq_banach W j node hδ hεL hπ a₀ hW Y O hU hCylinder a v
      (hReadY a.val ha.1) (hReadO a.val ha.1) (hRegion a ha v hv) hd
  obtain ⟨ρ,hρ,N,hN,hBase,hSub,hρle,hSmooth,hC1⟩ :=
    exists_uniformC1_of_restoredModel hU hg hh p q₀ N₁ ρ₀ hρ₀ hN₁ hq₀
      hp.continuousOn hp₀ (flatEquation D) hEq
  refine ⟨ρ,hρ,N,hN,hBase,?_,hSmooth,hC1⟩
  intro a ha v hv
  exact hRegion a (hSub ha) v (ball_subset_ball hρle hv)


/-- The equation and its actual state derivative vary uniformly on a
fixed source ball in the original retained target norm. These are exactly
h⁻¹ ∘ Fε ∘ g from the previously retained local-S frame family. -/
theorem exists_trineUniformC1 (hW : W.PhysicalDomains) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set (D).gauge.neighborhood),
      IsOpen N ∧ (⟨a₀,(D).gauge.base_mem⟩ : (D).gauge.neighborhood) ∈ N ∧
      (∀ a ∈ N, MapsTo ((D).source a) (ball (0 : X) ρ)
        (W.trineMeasured j.1 side j.2.2 node a.val.val a.val.property).region) ∧
      (∀ a ∈ N, ∀ v ∈ ball (0 : X) ρ, ContDiffAt ℝ ∞ (pulledEquation D a) v) ∧
      UniformStateC1On (pulledEquation D) N ρ := by
  obtain ⟨ρ,hρ,N,hN,hBase,hRegion,hSmooth,hC1⟩ :=
    exists_trineUniformC1Flat W j node hδ hεL hπ a₀ hW
  let L : StripLp (E := Fibre) 4 ≃ₗᵢ[ℝ]
      Lp Fibre 4 (faceConformalMeasure side node a₀.val) :=
    (faceConformalLpIsometry side node a₀.property).symm
  have hEq : pulledEquation D = fun a v ↦ L (flatEquation D a v) :=
    funext fun a ↦ funext fun v ↦ pulledEquation_eq_flat D a v
  have hSmooth' : ∀ a ∈ N, ∀ v ∈ ball (0 : X) ρ,
      ContDiffAt ℝ ∞ (pulledEquation D a) v := by
    intro a ha v hv
    rw [hEq]
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp v (hSmooth a ha v hv)
  refine ⟨ρ,hρ,N,hN,hBase,hRegion,hSmooth',?_⟩
  rw [hEq]
  exact hC1.postcomp_isometry
    (fun a ha v hv ↦ (hSmooth a ha v hv).differentiableAt (by simp)) L

/-- Zero is not substituted for the genuine residual of the preglue. -/
theorem trinePulledEquation_zero (a : (D).gauge.neighborhood) :
    pulledEquation D a 0 = ((D).target a).symm
      ((W.trineMeasured j.1 side j.2.2 node a.val.val a.val.property).equation 0) := by
  simp only [pulledEquation,map_zero]

end JainFirst.Unconditional.DiscEquationContinuity
