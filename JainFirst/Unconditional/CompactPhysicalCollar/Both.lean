module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Jets
public import JainFirst.Unconditional.CompactPhysicalCollar.Signs
import all JainFirst.Floer.StripDomain

/-! Uniform convergence of the feature and first derivative on both exteriors and on the intervening window. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalCollar
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (F : AmbientFlow C) (a b : C(ChordInterval × ChordInterval,D → UnitSphere))


open JainFirst.Unconditional.StageGluing.Frames.Transport (stripParameter_val_le endLeft endRight)
open JainFirst.Native.BlockG2 (lengthShift_stripParameter)

open StageGluing.Frames.Transport ContinuationEquationContinuity
  CompactEndPhase

variable (U : Transports C a b)
local notation "c₀" => γ chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m
local notation "seam" => (fun r ↦ C.straightC (splice C a b (r / 2)))
local notation "straightOf" Y:max => (fun r : ℝ ↦ C.straightC (Y r))

local notation "JL" => endJet C F a ⟨U.left⟩ (fun d ↦ (endLeft (U.left d))ᵀ)
local notation "JR" => endJet C F b ⟨U.right⟩ (fun d ↦ (endRight (U.right d))ᵀ)

theorem feature_control
    (Y : ℝ → C(Square,Target)) (κ : ℝ → ℝ) {N : ℝ}
    (hκ : ContDiff ℝ ∞ κ)
    (hY : ContMDiffOn 𝓘(ℝ,ℝ × Point) Iₛ ∞
      (fun p ↦ stripMap (Y p.1) p.2) (Ici N ×ˢ S₀))
    (hG : ∀ L, N ≤ L → validInput C a b U Y κ L)
    (H : ∀ R : Ici N, Fr (Y R))
    (hH : ∀ R : Ici N, FollowsShift C F a b U R (-κ R) (H R))
    (s t : Ici N → ℝ)
    (hs : ∀ R : Ici N, -κ R + R.val / 2 = s R)
    (ht : ∀ R : Ici N, -κ R + -(R.val / 2) = t R)
    (ha : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap b) S₀)
    (hl : ∀ R : Ici N, ∀ z ∈ S₀, z.1 ≤ κ R - 1 →
      stripMap (Y R) z = stripMap a (z.1 + s R,z.2))
    (hr : ∀ R : Ici N, ∀ z ∈ S₀, κ R + 1 ≤ z.1 →
      stripMap (Y R) z = stripMap b (z.1 + t R,z.2))
    (ℓ : C(Square,ℝ)) (hℓ : ContDiffOn ℝ ∞ (stripMap ℓ) S₀)
    (p : Ici N)
    (hlj : TendstoUniformlyOn (fun R ↦ JL (s R)) (JL (s p)) (𝓝 p) S₀)
    (hrj : TendstoUniformlyOn (fun R ↦ JR (t R)) (JR (t p)) (𝓝 p) S₀) :
    let B := fun R : Ici N ↦ ℓ.prodMk (cobordismFixedBoundaryFeature incl (Y R) (H R).matrix)
    TendstoUniformlyOn (fun R ↦ featureJet (B R)) (featureJet (B p)) (𝓝 p) S₀ := by
  let G := fun R : Ici N ↦ cobordismFixedBoundaryFeature incl (Y R) (H R).matrix
  have hj := joint_smooth C F a b U Y κ hκ hY hG
  have hjo (R : Ici N) (z : Point) (hz : z ∈ S₀) :=
    joint_eq C F a b U Y κ R (H R) (hH R) z hz
  have hc : Continuous (fun r : Ici N ↦ κ r) := hκ.continuous.comp continuous_subtype_val
  refine tendstoUniformlyOn_featureJet_prodMk_fixed ℓ hℓ G ?_ p ?_
  · intro R
    have h := hj.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz ↦ ⟨R.property,hz⟩)
    exact h.congr (hjo R)
  refine tendstoUniformlyOn_of_exteriors _ (fun R ↦ JL (s R)) (fun R ↦ JR (t R))
    (fun R ↦ κ R - 1) (fun R ↦ κ R + 1)
    (hc.sub continuous_const) (hc.add continuous_const) p ?_ ?_ hlj hrj ?_
  · intro R z hz hfar
    exact featureJet_eq_readoutFirstJet_of_eqOn
      (straightTransportFeatures C a ⟨U.left⟩)
      (contDiffOn_straightTransportFeatures C a ha ⟨U.left⟩) (G R) _
      (exterior_smooth C F) (fun d ↦ (endLeft (U.left d))ᵀ) (s R)
      (isOpen_lt continuous_fst continuous_const)
      (fun z hz h ↦ left_exterior C F a b U (H R) (hH R) (hs R) hz
        (by change z.1 < κ R - 1 at h; linarith) (hl R z hz h.le)) hz hfar
  · intro R z hz hfar
    exact featureJet_eq_readoutFirstJet_of_eqOn
      (straightTransportFeatures C b ⟨U.right⟩)
      (contDiffOn_straightTransportFeatures C b hb ⟨U.right⟩) (G R) _
      (exterior_smooth C F) (fun d ↦ (endRight (U.right d))ᵀ) (t R)
      (isOpen_lt continuous_const continuous_fst)
      (fun z hz h ↦ right_exterior C F a b U (H R) (hH R) (ht R) hz
        (by change κ R + 1 < z.1 at h; linarith) (hr R z hz h.le)) hz hfar
  intro l r
  exact tendstoUniformlyOn_featureJet_window p G (hj.of_le (by simp)) hjo l r

end JainFirst.Unconditional.CompactPhysicalCollar
