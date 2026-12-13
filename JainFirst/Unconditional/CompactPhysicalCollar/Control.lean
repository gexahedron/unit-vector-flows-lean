module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Both
import all JainFirst.Floer.StripDomain

/-! Apply the uniform jet estimate on the given physical collar, at every base length. -/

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
variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Amb
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

attribute [local instance] assemblyJetProper

variable {K : Floer.ContinuationData (sphereProductForm (Dart E))}
  {P : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {δ : ℝ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V) (F : AmbientFlow C)

open StageGluing.Frames.Transport ContinuationEquationContinuity CompactEndPhase
local notation "c₀" => x.val chordStart
local notation "Fr" m:max => CobordismFixedBoundaryAmbientFrame incl m

theorem negative_control {input : C(ChordInterval,Target)}
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    (U : Transports C u.map w.map) (e : NondegenerateEnd P L₀ L₁) {N : ℝ}
    (h : NegativeBreakingPreglueAt C w u N)
    (hv : ∀ L, N ≤ L → validInput C u.map w.map U (negativeBreakingPreglue C w u)
      (fun R ↦ -(R / 2)) L)
    (H : ∀ R : Ici N, Fr (negativeBreakingPreglue C w u R))
    (hH : ∀ R : Ici N, FollowsShift C F u.map w.map U R (R.val/2) (H R))
    (ℓ : C(Square,ℝ)) (hℓ : ContDiffOn ℝ ∞ (stripMap ℓ) S₀)
    (p : Ici N) :
    let B := fun R : Ici N ↦ ℓ.prodMk
      (cobordismFixedBoundaryFeature incl (negativeBreakingPreglue C w u R) (H R).matrix)
    TendstoUniformlyOn (fun R ↦ featureJet (B R)) (featureJet (B p)) (𝓝 p) S₀ := by
  refine feature_control C F u.map w.map U (negativeBreakingPreglue C w u) (fun R ↦ -(R / 2))
    (by fun_prop) (contMDiffOn_negativeBreakingPreglue_joint C w u h) hv H
    (fun R ↦ by simp only [neg_neg]; exact hH R) (fun R ↦ R.val) (fun _ ↦ 0)
    (fun R ↦ by ring) (fun R ↦ by ring) u.smooth w.smooth ?_ ?_ ℓ hℓ p ?_ ?_
  · intro R z hz hfar
    have hs : z + ((R : ℝ),0) = (z.1 + (R : ℝ),z.2) := by
      apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,add_zero]
    simpa only [hs] using
      (h.at_length R R.property).beyond z hz hfar
  · intro R z hz hfar
    simpa only [add_zero,Prod.mk.eta] using (h.at_length R R.property).central z hz hfar
  · exact shifted_jet C F e u ⟨U.left⟩ U.left_certified _ _ continuous_subtype_val p
  exact fixed_jet C F _ _ _ p

theorem positive_control {output : C(ChordInterval,Target)}
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    (U : Transports C w.map u.map) (e : NondegenerateEnd P L₀ L₁) {N : ℝ}
    (h : PositiveBreakingPreglueAt C w u N)
    (hv : ∀ L, N ≤ L → validInput C w.map u.map U (positiveBreakingPreglue C w u)
      (fun R ↦ R / 2) L)
    (H : ∀ R : Ici N, Fr (positiveBreakingPreglue C w u R))
    (hH : ∀ R : Ici N, FollowsShift C F w.map u.map U R (-(R.val/2)) (H R))
    (ℓ : C(Square,ℝ)) (hℓ : ContDiffOn ℝ ∞ (stripMap ℓ) S₀)
    (p : Ici N) :
    let B := fun R : Ici N ↦ ℓ.prodMk
      (cobordismFixedBoundaryFeature incl (positiveBreakingPreglue C w u R) (H R).matrix)
    TendstoUniformlyOn (fun R ↦ featureJet (B R)) (featureJet (B p)) (𝓝 p) S₀ := by
  refine feature_control C F w.map u.map U (positiveBreakingPreglue C w u) (fun R ↦ R / 2)
    (by fun_prop) (contMDiffOn_positiveBreakingPreglue_joint C w u h) hv H
    hH (fun _ ↦ 0) (fun R ↦ -R.val)
    (fun R ↦ by ring) (fun R ↦ by ring) w.smooth u.smooth ?_ ?_ ℓ hℓ p ?_ ?_
  · intro R z hz hfar
    simpa only [add_zero,Prod.mk.eta] using (h.at_length R R.property).central z hz hfar
  · intro R z hz hfar
    have hs : z - ((R : ℝ),0) = (z.1 + -(R : ℝ),z.2) := by
      apply Prod.ext
      · rw [Prod.fst_sub,sub_eq_add_neg]
      · simp only [Prod.snd_sub,sub_zero]
    simpa only [hs] using
      (h.at_length R R.property).beyond z hz hfar
  · exact fixed_jet C F _ _ _ p
  exact shifted_jet C F e u ⟨U.right⟩ U.right_certified _ _ continuous_subtype_val.neg p


end JainFirst.Unconditional.CompactPhysicalCollar
