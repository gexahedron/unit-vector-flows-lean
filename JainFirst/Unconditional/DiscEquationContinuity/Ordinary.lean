module

public import JainFirst.Unconditional.DiscEquationContinuity.OrdinaryModel
public import JainFirst.Unconditional.DiscEquationContinuity.Generic

/-!
# Uniform C1 continuity of the original ordinary disc-face equations

Every ordinary stage, including the empty stage, retains its original W,
marked face, attaching node, positive weight, reference scale and the
source identification already selected by DiscScaleFrames. The actual
nonzero centre and physical coefficient formula enter the Banach model.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscEquationContinuity

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear DiscScaleFrames
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pos" => Ioi (0 : ℝ)
local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
  (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage) (node : ℝ) (a₀ : Pos)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Bkg" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "tag" => (⟨stage,c⟩ : RetainedOrdinaryDiscTag P)
local notation "D" => (ordinaryFrames W hw stage c node a₀)
local notation "A" => (D).gauge.neighborhood
local notation "base" => (⟨a₀,(D).gauge.base_mem⟩ : A)
local notation "SectionAt" a:max => W.ordinaryMeasured stage c node (a : Pos).val (a : Pos).property
local notation "X₀" => FaceConformalW1p c.2.1 node a₀.val δ (SectionAt a₀).native.chart.planes
local notation "Y₀" => Lp Fibre 4 (faceConformalMeasure c.2.1 node a₀.val)

local instance : ProperSpace Bkg := by
  let : FiniteDimensional ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.finiteDimensional
  let : FiniteDimensional ℝ (Dart E → Matrix (Fin 3) (Fin 3) ℝ) := inferInstance
  let : FiniteDimensional ℝ (Dart E → Fin 3 → ℝ) := inferInstance
  let : FiniteDimensional ℝ (RoundGraphSpatialFeature E) := by
    change FiniteDimensional ℝ
      (ℝ × ((Dart E → Fin 3 → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ)))
    infer_instance
  let : FiniteDimensional ℝ (RoundGraphSpatialJetFeatures E) := by
    change FiniteDimensional ℝ (RoundGraphSpatialFeature E ×
      (RoundGraphSpatialFeature E × RoundGraphSpatialFeature E))
    infer_instance
  let : FiniteDimensional ℝ Bkg := inferInstance
  exact FiniteDimensional.proper ℝ Bkg

/-- Full uniform value and actual state-derivative continuity of the
ordinary row, expressed through its canonical fixed L4 density reader.
All source identifications are exactly the already retained ones. -/
theorem exists_ordinary_flat_uniformC1 (hW : W.PhysicalDomains) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set A),
      IsOpen N ∧ base ∈ N ∧
      (∀ a ∈ N, ∀ v ∈ closedBall (0:X₀) ρ,
        (D).source a v ∈ (SectionAt a.val).region) ∧
      (∀ a ∈ N, ∀ v ∈ ball (0:X₀) ρ,
        ContDiffAt ℝ ∞ (flatEquation D a) v) ∧
      UniformStateC1On (flatEquation D) N ρ := by
  obtain ⟨U,K,β,offset,Nc,hU,hK,hKU,_hDom,hG,hZ,hβ,hOffset,hNc,hBasec,
    hRange,hRead,hOffRead⟩ :=
    exists_ordinary_local_coefficient_data W hw stage c node a₀ hW
  obtain ⟨B,hB,ρ₀,hρ₀,Nr,hNr,hBaser,hWindow⟩ := (D).exists_local_window
  let N₀ := Nc ∩ Nr
  have hN₀ : IsOpen N₀ := hNc.inter hNr
  have hBase : base ∈ N₀ := ⟨hBasec,hBaser⟩
  let p := ordinaryParameter W hw stage c node a₀ β offset
  have hp : Continuous p :=
    continuous_ordinaryParameter W hw stage c node a₀ β offset hβ hOffset
  have hp₀ : (p base,0) ∈ restoredParameterDomain U W.radius :=
    ordinaryParameter_zero_mem W hw stage c node a₀ hK hKU β offset hRange base
  have hHad := contDiffOn_fiberHadamardFactor hU isOpen_ball
    (convex_ball (0:Fibre) W.radius) (mem_ball_self W.radius_pos) hZ
  have hEq (a : A) (ha : a ∈ N₀) (v : X₀) (hv : v ∈ ball (0:X₀) ρ₀)
      (hDomain : (p a,v) ∈ restoredParameterDomain U W.radius) :
      flatEquation D a v = restoredBanachEquation (ordinaryFixedPhysicalPrincipal tag)
        (fiberHadamardFactor (ordinaryFixedPhysicalZeroth tag)) U W.radius
        hG.continuousOn hHad.continuousOn (p a,v) :=
    ordinaryFlatEquation_eq_model W hw stage c node a₀ hW hU hG hZ β offset a
      (hRead a ha.1) (hOffRead a ha.1) v
      ((hWindow a ha.2).2.2 v (ball_subset_closedBall hv)) hDomain
  obtain ⟨ρ,hρ,N,hN,hBaseN,hNN₀,hρle,hSmooth,hC1⟩ :=
    exists_uniformC1_of_restoredModel hU hG hHad p base N₀ ρ₀ hρ₀
      hN₀ hBase hp.continuousOn hp₀ (flatEquation D) hEq
  refine ⟨ρ,hρ,N,hN,hBaseN,?_,hSmooth,hC1⟩
  intro a ha v hv
  exact (hWindow a (hNN₀ ha).2).2.2 v (closedBall_subset_closedBall hρle hv)

/-- The original action uses the exact target identification retained
with the source frames. Passing back through its fixed density isometry
preserves the uniform C1 conclusion and all original source regions. -/
theorem exists_ordinary_uniformC1 (hW : W.PhysicalDomains) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set A),
      IsOpen N ∧ base ∈ N ∧
      (∀ a ∈ N, ∀ v ∈ closedBall (0:X₀) ρ,
        (D).source a v ∈ (SectionAt a.val).region) ∧
      (∀ a ∈ N, ∀ v ∈ ball (0:X₀) ρ,
        ContDiffAt ℝ ∞ (pulledEquation D a) v) ∧
      UniformStateC1On (pulledEquation D) N ρ := by
  obtain ⟨ρ,hρ,N,hN,hBase,hRegion,hSmooth,hC1⟩ :=
    exists_ordinary_flat_uniformC1 W hw stage c node a₀ hW
  let L := (faceConformalLpIsometry (E := Fibre) c.2.1 node a₀.property).symm
  have hSmooth' (a : A) (ha : a ∈ N) (v : X₀) (hv : v ∈ ball (0:X₀) ρ) :
      ContDiffAt ℝ ∞ (pulledEquation D a) v := by
    change ContDiffAt ℝ ∞ (fun w ↦ L (flatEquation D a w)) v
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp v (hSmooth a ha v hv)
  have hC1' := hC1.postcomp_isometry
    (fun a ha v hv ↦ (hSmooth a ha v hv).differentiableAt (by simp)) L
  exact ⟨ρ,hρ,N,hN,hBase,hRegion,hSmooth',hC1'⟩

/-- A fixed closed source ball has uniform continuity of the exact
retained equation and its actual Frechet derivative. Its boundary is
still inside the open smooth original chart region. -/
theorem exists_ordinary_closed_uniformC1 (hW : W.PhysicalDomains) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set A),
      IsOpen N ∧ base ∈ N ∧
      (∀ a ∈ N, ∀ v ∈ closedBall (0:X₀) ρ,
        (D).source a v ∈ (SectionAt a.val).region ∧ ContDiffAt ℝ ∞ (pulledEquation D a) v) ∧
      ∀ a₁ ∈ N, ∀ e > (0:ℝ), ∀ᶠ a in 𝓝[N] a₁,
        ∀ v ∈ closedBall (0:X₀) ρ,
          dist (pulledEquation D a v) (pulledEquation D a₁ v) < e ∧
          dist (fderiv ℝ (E := X₀) (F := Y₀)
            (fun w : X₀ ↦ pulledEquation (E := Fibre)
              (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a w) v)
            (fderiv ℝ (E := X₀) (F := Y₀)
              (fun w : X₀ ↦ pulledEquation (E := Fibre)
                (Q := fun b : Pos ↦ SectionAt b) (a₀ := a₀) D a₁ w) v) < e := by
  obtain ⟨r,hr,N,hN,hBase,hRegion,hSmooth,hC1⟩ :=
    exists_ordinary_uniformC1 W hw stage c node a₀ hW
  have hBall : closedBall (0:X₀) (r/2) ⊆ ball (0:X₀) r :=
    closedBall_subset_ball (half_lt_self hr)
  refine ⟨r/2,half_pos hr,N,hN,hBase,?_,?_⟩
  · intro a ha v hv
    exact ⟨hRegion a ha v (ball_subset_closedBall (hBall hv)),hSmooth a ha v (hBall hv)⟩
  · intro a₁ ha₁ e he
    exact (hC1 a₁ ha₁ e he).mono fun a h v hv ↦ h v (hBall hv)

end JainFirst.Unconditional.DiscEquationContinuity
