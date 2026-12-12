module

public import JainFirst.Unconditional.FixedContinuationChain.PacketAngle
public import JainFirst.Unconditional.FixedContinuationChain.CommonCost
public import JainFirst.Unconditional.FixedContinuationChain.PhysicalSquare
public import JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm

/-! The weighted Fredholm index in the given normalized packet has the
fixed end correction on the physical tapered representative. -/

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

local instance normalizedSquareRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance normalizedSquareAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance normalizedSquareSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct
local instance normalizedSquareFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

theorem normalized_square
    (W : NativeCylindricalTestWindow hR) (low high : Brane) (x : Bool → Key)
    (c : Key → ℝ) (hc : CommonCost W low high c)
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    {L₀ L₁ : Set Target}
    (C : MixedStageCobordismRelativeSections D (stripLabels L₀ L₁))
    (hC₀ : ∀ x (hx : j₀ x ∈ L₀), C.plane false ⟨j₀ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ L₁), C.plane true ⟨j₁ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (v : C(Square,Target)) (F : CobordismFixedBoundaryAmbientFrame incl v)
    (hv₀ : ∀ t, v (t,chordStart) ∈ range j₀) (hv₁ : ∀ t, v (t,chordFinish) ∈ range j₁)
    (hl : ∀ t, v (t,chordStart) ∈ L₀) (hu : ∀ t, v (t,chordFinish) ∈ L₁)
    (P : Bool → ℝ → Submodule ℝ Fibre)
    (hP : P = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)
    (hω : (ωE).IsNondegenerate)
    (r : Fibre ≃L[ℝ] Raw) (hRound : mixedStageCobordismRelativeRoundReadout D F r)
    (hArea : ∀ q y z, (ωE).eval₂ (v q) (F.frame q y) (F.frame q z) =
      (ωE).eval₂ (v (mid,mid)) y z)
    (hShear : ∀ d a w, (F.frame (face d,chordStart) (continuationIndexFibreShear a w) : Fibre) =
      continuationIndexFibreShear a (F.frame (face d,chordStart) w))
    (hEnd : ∀ d t, mixedStageCobordismRelativeComplexFrame D F r hRound (face d,t) =
      mixedStageCobordismRelativeComplexFrame D F r hRound (face d,mid))
    (hV : ∀ d, v (face d,chordStart) = atCorner W (x d))
    (δ : ℝ) (Q : Bool → Bool → Submodule ℝ Fibre) (J : AlmostComplexStructure Fibre)
    (L : StripW1p δ P 4 →L[ℝ] StripLp (E := Fibre) 4)
    (A : FiniteHNormalizedAnalyticPacket δ P Q (fun d ↦ endGain W (x d))
      (hω.symplecticFormAt (v (mid,mid))) J L)
    (ht : ∀ d b w, w ∈ continuationIndexNormalizedEndPlanes Q (fun d ↦ endGain W (x d)) d b ↔
      (shifted W low high (x d) b).TangentAt ((x d).2 chordStart)
        (fromCorner W (x d) (v (face d,chordStart)) (F.frame (face d,chordStart) w))) :
    SquareIndex C v (fun d t ↦ v (face d,t))
      (fun d ↦ c (x d) + endAngle C (fun t ↦ v (face d,t))) L.index := by
  let form₀ := hω.symplecticFormAt (v (mid,mid))
  let J₁ := mixedStageCobordismRelativeCommonRound D F
  have hσ : mixedStageCobordismRelativeCommonForm D F = form₀ := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro z
    change mixedStageCobordismRelativeCommonForm D F w z =
      hω.symplecticFormAt (v (mid,mid)) w z
    rw [mixedStageCobordismRelativeCommonForm_eval D F hArea (mid,mid),hArea,
      SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  have hComp : form₀.Compatible J₁ := by
    rw [← hσ]
    exact mixedStageCobordismRelativeCommonForm_roundCompatible D F
  obtain ⟨m,e,a,Ω,hm,hr,hFR,hΩ,hCompat,hI,he⟩ :=
    exists_mixedStageCobordismRelativeEuclideanNormalForm D F r hRound hArea
  have heArea (w z : Fibre) : Ω (e w) (e z) = hω.symplecticFormAt (v (mid,mid)) w z := by
    rw [← hΩ,he (mid,mid),hArea,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  let gain (d : Bool) := endGain W (x d)
  obtain ⟨T,hTe,hTg,hTp,hA⟩ := packet_angle δ P Q gain (v (mid,mid)) hω J J₁ L
    A hComp e Ω hΩ hCompat heArea hI
  have hRead (d : Bool) : Reads W low high (x d) (T d) :=
    end_reading W low high (x d) (T d) v F (face d,chordStart) a e (hTe d) (hTg d) _
      (hTp d) (hV d) hFR (he _) (hShear d) (ht d)
  unfold CommonCost at hc
  choose q w hq hw hcost using fun d ↦ hc m hm (x d) (T d) (hRead d)
  obtain ⟨B,hB,hB',hi⟩ := hA q hq w hw
  apply physical_square j₀ j₁ C hC₀ hC₁ v F hv₀ hv₁ hl hu P hP
    e a r hr hRound hEnd L.index (fun d ↦ c (x d)) B hB hB'
  rw [hcost,hcost]
  exact hi

end JainFirst.Unconditional.FixedContinuationChain
