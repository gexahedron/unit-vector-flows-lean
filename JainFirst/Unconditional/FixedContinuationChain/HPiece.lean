module

public import JainFirst.Unconditional.FixedContinuationChain.NormalizedSquare
public import JainFirst.Unconditional.FixedContinuationChain.PhysicalPiece
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrism
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPhysicalFrame
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHRoundReadback

/-! Read the original finite-neck normalized derivative as a piece of a matched chain. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped unitInterval ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 GraphTrace NativeInterface.V2
open Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

local instance finiteHPieceRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance finiteHPieceAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance finiteHPieceSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct
local instance finiteHPieceFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {R : ℝ} {hR : 0 < R} {n : ℕ}
local notation "Key" => ℝ × (I → Target)
local notation "V" => H (n+1)
local notation "Brane" => BraneData Model Target

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "RealV" => realSubspace (Fin (n+1))


open ContinuationActualIndexAttachment Pairwise.NativeRelativeContinuationMoving ContinuationRemovable

theorem finiteH_indexed_piece
    (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (low high : Brane) (c : Key → ℝ) (hc : CommonCost W low high c)
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    {L₀ L₁ : Set Target}
    (C : MixedStageCobordismRelativeSections D (stripLabels L₀ L₁))
    (hC₀ : ∀ x (hx : j₀ x ∈ L₀), C.plane false ⟨j₀ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ L₁), C.plane true ⟨j₁ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (p : Piece W (stripLabels L₀ L₁)) (hp : p.clock = compactClock forward T)
    (F : CobordismFixedBoundaryAmbientFrame incl (finiteHTaperedCenter W forward T p.map))
    (hRotation : MovingFrameRotationData (finiteHTaperedCenter W forward T p.map) F)
    (hStat : ∀ d t, p.map (face d,t) = p.map (face d,chordStart))
    (hω : (ωE).IsNondegenerate) :
    let v := finiteHTaperedCenter W forward T p.map
    let x (d : Bool) : Key := (compactClock forward T (face d), fun t ↦ p.map (face d,t))
    ∀ (hv₀ : ∀ t, v (t,chordStart) ∈ range j₀) (hv₁ : ∀ t, v (t,chordFinish) ∈ range j₁)
      (P : Bool → ℝ → Submodule ℝ Fibre),
    P = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁ →
    ∀ (δ : ℝ) (Q : Bool → Bool → Submodule ℝ Fibre) (J : AlmostComplexStructure Fibre)
      (L : StripW1p δ P 4 →L[ℝ] StripLp (E := Fibre) 4),
    FiniteHNormalizedAnalyticPacket δ P Q (fun d ↦ endGain W (x d))
      (hω.symplecticFormAt (v (mid,mid))) J L →
    (∀ d b w, w ∈ continuationIndexNormalizedEndPlanes Q (fun d ↦ endGain W (x d)) d b ↔
      (shifted W low high (x d) b).TangentAt ((x d).2 chordStart)
        (finiteHPhysicalVerticalFrame W forward T p.map F (face d,chordStart) w)) →
    Piece.Indexed C c p L.index := by
  intro v x hv₀ hv₁ P hP δ Q J L A ht
  have hs : p.slice 0 = v := by
    have he : p.prism = originalCollarPrismPush W (continuous_compactClock forward T) p.map := by
      apply ContinuousMap.ext
      rintro ⟨s,t,r⟩
      change planarGaugeMotion W (-((r : ℝ) * p.clock s)) (p.map (s,t)) = _
      rw [hp]
      rfl
    unfold Piece.slice
    rw [he]
    exact finiteH_originalCollarPrism_start W forward T p.map
  have hl (s : I) : v (s,chordStart) ∈ L₀ := by
    rw [← hs]
    exact p.slice_low 0 s
  have hu (s : I) : v (s,chordFinish) ∈ L₁ := by
    rw [← hs]
    exact p.slice_high 0 s
  obtain ⟨r,hRound,hArea,hShear,hEnd⟩ := exists_finiteH_roundFrameReadback W forward T p.map F hRotation hStat
  apply Piece.indexed_of_slice_eq W C c p hs
  have hx : p.face = x := by
    funext d
    unfold Piece.face
    rw [hp]
  rw [hx]
  refine normalized_square W low high x c hc j₀ j₁ C hC₀ hC₁ v F hv₀ hv₁ hl hu P hP
    hω r hRound hArea hShear hEnd (fun _ ↦ rfl) δ Q J L A ?_
  intro d b w
  have h := ht d b w
  rw [finiteHPhysicalVerticalFrame_apply] at h
  exact h


end JainFirst.Unconditional.FixedContinuationChain
