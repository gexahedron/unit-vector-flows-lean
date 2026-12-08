module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeAffineReadback
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalPackingResidual
public import JainFirst.StripBubble2Separation
import all JainFirst.StripBubble2Separation
import all JainFirst.Unconditional.ContinuationBubbles.FootprintBudget
import all JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalPackingResidual

/-! An old actual packed physical core pulls back to an exact affine
footprint of the same compact trim. The upper half-turn changes only
the signed scalar, not its original physical budget. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

theorem signed_boundary_old_footprint_preimage (upper : Bool) (s : R2) (shift : ℝ)
    (c : ℂ) (r : ℝ) (T : Set ℂ) :
    (fun z : ℂ ↦ LInv (boundarySourceAffine upper s z) + (shift : ℂ)) ⁻¹'
        (L ⁻¹' physicalBubbleFootprint c r T) =
      StripCompactness.affineFootprint (boundarySourceAffineInv upper s (L (c-(shift:ℂ))))
        (if upper then -r else r) T := by
  let B := boundarySourceAffine upper s
  let k := boundarySourceAffineInv upper s (L (c-(shift:ℂ)))
  let δ : ℝ := if upper then -r else r
  let act (z : ℂ) := LInv (B z) + (shift : ℂ)
  have hB : B k = L (c-(shift:ℂ)) :=
    boundarySourceAffine_rightInverse upper s _
  have hSign : (if upper then -δ else δ) = r := by cases upper <;> simp [δ]
  have hAct (x : ℂ) : act (k+δ • x) = c + r • x := by
    have h := congrFun (boundarySourceAffine_comp_planeRescale upper s k δ) x
    change B (k+δ • x) = L (LInv (B k)+(if upper then -δ else δ) • x) at h
    rw [hSign,hB,Complex.equivRealProdCLM.symm_apply_apply] at h
    rw [show act (k+δ • x) = LInv (B (k+δ • x)) + (shift:ℂ) from rfl,h,
      Complex.equivRealProdCLM.symm_apply_apply]
    abel
  have hInj : Injective act := fun x y h ↦ boundarySourceAffine_injective upper s
    (Complex.equivRealProdCLM.symm.injective (add_right_cancel h))
  ext z
  constructor
  · intro hz
    change L (act z) ∈ physicalBubbleFootprint c r T at hz
    obtain ⟨q,⟨x,hx,hxq⟩,hq⟩ := hz
    have hcx : c+r • x = q := by simpa only [Complex.real_smul] using hxq
    refine ⟨x,hx,hInj ?_⟩
    rw [hAct,hcx,Complex.equivRealProdCLM.injective hq]
  · rintro ⟨x,hx,rfl⟩
    change L (act (k+δ • x)) ∈ physicalBubbleFootprint c r T
    rw [hAct]
    exact ⟨c+r • x,⟨x,hx,by rw [Complex.real_smul]⟩,rfl⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

theorem PhysicalAffinePacking.signedBoundary_fixed_core_affine_readback
    (P : PhysicalAffinePacking u δ N) (top : Bool) (s : R2) (shift : ℝ) (k n : ℕ) :
    let B := LInv ∘ boundarySourceAffine top s
    B ⁻¹' ((fun z : ℂ ↦ z + (shift : ℂ)) ⁻¹' (L ⁻¹' P.covered k n)) =
      ⋃ i, StripCompactness.affineFootprint
        (boundarySourceAffineInv top s (L (P.center i n-(shift:ℂ))))
        (if top then -P.scale i n else P.scale i n)
        (trimmedBubbleDomain (P.domain i) (P.attachment i) k) := by
  dsimp only
  rw [PhysicalAffinePacking.covered,Set.preimage_iUnion,Set.preimage_iUnion,Set.preimage_iUnion]
  congr 1
  funext i
  exact signed_boundary_old_footprint_preimage top s shift (P.center i n) (P.scale i n) _

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.signedBoundary_fixed_core_affine_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.signedBoundary_fixed_core_affine_readback
