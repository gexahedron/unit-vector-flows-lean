module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPrincipalClosed
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-! The continued section's literal principal is an ACS compatible
with the pointwise physical two-form carried by its *same* centre
frame. It need not preserve a fixed form in that physical frame. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2 Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

def continuationActualPrincipal (S : SpatialStripTube I (M := M) δ planes)
    (D : ContinuationData form) (z : Point) : AlmostComplexStructure E where
  toLinearMap := (S.continuationPrincipalInFrame D z 0).toLinearMap
  square_neg := by
    let h₀ : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
    let e := S.tube_frame z 0 h₀
    let J := D.complexStructure.tangentEndomorphism (z,S.tube (z,0))
    ext v
    have hP (w : E) : S.continuationPrincipalInFrame D z 0 w = e (J (e.symm w)) := by
      rw [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left h₀]
      rfl
    change S.continuationPrincipalInFrame D z 0 (S.continuationPrincipalInFrame D z 0 v) = -v
    rw [hP, hP, e.symm_apply_apply, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
      map_neg,e.apply_symm_apply]

def continuationActualForm (S : SpatialStripTube I (M := M) δ planes)
    (hω : form.IsNondegenerate) (z : Point) : SymplecticForm E :=
  let e := S.tube_frame z 0 (mem_ball_self S.radius_pos)
  (hω.symplecticFormAt (S.tube (z,0))).transport e.toLinearEquiv

theorem continuationActualPrincipal_compatible (S : SpatialStripTube I (M := M) δ planes)
    (D : ContinuationData form) (hω : form.IsNondegenerate) (z : Point) :
    (continuationActualForm S hω z).Compatible (continuationActualPrincipal S D z) := by
  let h₀ : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  let e := S.tube_frame z 0 h₀
  let y := S.tube (z,0)
  let J := D.complexStructure.tangentEndomorphism (z,y)
  let σ := continuationActualForm S hω z
  let P := continuationActualPrincipal S D z
  have hσ (u v : E) : σ u v = (form.eval₂ y (e.symm u) (e.symm v) : ℝ) :=
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hω y (e.symm u) (e.symm v)
  have he (v : E) : e.symm (P v) = J (e.symm v) := by
    change e.symm (S.continuationPrincipalInFrame D z 0 v) = _
    rw [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left h₀]
    exact e.symm_apply_apply _
  refine (σ.compatible_iff P).mpr ⟨(σ.invariant_iff P).mpr ?_,?_⟩
  · intro u v
    rw [hσ,hσ,he,he]
    exact D.invariant z y (e.symm u) (e.symm v)
  · intro v hv
    rw [hσ,he]
    exact D.tame z y (e.symm v) fun hm ↦ hv (e.symm.injective (hm.trans e.symm.map_zero.symm))

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
