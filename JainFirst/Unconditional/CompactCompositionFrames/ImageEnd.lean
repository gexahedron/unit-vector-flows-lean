module

public import JainFirst.Pairwise.OutgoingPhysicalPair
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds
import all JainFirst.NativeInterface.V2.Ends
import all JainFirst.HamiltonianBubbleTransport
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! The differential of the time-one map carries both transverse planes. This proves nondegeneracy for the deterministically transported outgoing datum. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width

open JainFirst.Unconditional.ContinuationBreakingFrames


open JainFirst.Floer.V4 JainFirst.Floer.V4.UpperTransport JainFirst.NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hω : form.IsSymplectic)
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : N₀ → M} {j : N₁ → M}

local notation "nd" => hω.isNondegenerate

theorem image_nondegenerate
    (hn : NondegeneratePair (I₀ := I₀) (I₁ := I₁) P nd i j (chordFlow P 0))
    (hL : (nd).IsLagrangianEmbedding I₁ (chordFlow A 0 1 ∘ j)) :
    NondegeneratePair (I₀ := I₀) (I₁ := I₁) (upperFrameData A P hω) nd i
      (chordFlow A 0 1 ∘ j) (chordFlow (upperFrameData A P hω) 0) := by
  refine ⟨hn.1,hL,hamiltonianFlow_chordFlow _ nd,?_⟩
  let g := chordFlowDiffeomorph A hω 0 1
  let f := chordFlow P 0 1
  have he : chordFlow (upperFrameData A P hω) 0 1 = g ∘ f :=
    funext fun x ↦ upper_flow A P hω x 1
  have hf : ContMDiff I I ∞ f := (chordFlowDiffeomorph P hω 0 1).contMDiff
  have hj := hn.2.1.isImmersion.contMDiff
  intro a b hab
  rw [he] at hab ⊢
  have he' : f (i a) = j b := g.injective hab
  have h := hn.2.2.2 a b he'
  change IsCompl (((mfderiv I₀ I i a).range).map (mfderiv I I f (i a)).toLinearMap)
    ((mfderiv I₁ I j b).range.map LinearMap.id) at h
  rw [Submodule.map_id] at h
  change IsCompl (((mfderiv I₀ I i a).range).map (mfderiv I I (g ∘ f) (i a)).toLinearMap)
    ((mfderiv I₁ I (g ∘ j) b).range.map LinearMap.id)
  rw [Submodule.map_id, mfderiv_comp _ (g.contMDiff.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)), mfderiv_comp _ (g.contMDiff.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp))]
  let e := g.mfderivToContinuousLinearEquiv (by simp) (f (i a))
  have h' := Submodule.isCompl_map e.toLinearEquiv h
  have hgi : e.toLinearEquiv.toLinearMap = (mfderiv I I g (f (i a))).toLinearMap := by
    exact congrArg ContinuousLinearMap.toLinearMap
      (Diffeomorph.mfderivToContinuousLinearEquiv_coe g (by simp))
  rw [hgi,← Submodule.map_comp,← LinearMap.range_comp (mfderiv I₁ I j b).toLinearMap] at h'
  have hg (x y : M) (hxy : x = y) : (mfderiv I I g x : E →L[ℝ] E) = mfderiv I I g y := by
    subst y
    rfl
  change IsCompl _ (LinearMap.range (LinearMap.comp
    (mfderiv I I g (j b) : E →L[ℝ] E).toLinearMap (mfderiv I₁ I j b).toLinearMap))
  rw [hg _ _ he'.symm]
  exact h'

end JainFirst.Unconditional.CompactCompositionFrames
