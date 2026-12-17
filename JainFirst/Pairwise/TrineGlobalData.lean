module

public import JainFirst.Pairwise.TrineAmbientBothCircles
public import JainFirst.Pairwise.TrineGlobalHamiltonian

/-! One actual native Floer datum on all three spheres, with the two
prescribed local product structures and a globally smooth odd Hamiltonian. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A fixed actual open tube selected from the proved native construction. -/
def globalTube : Opens TrineProduct := Classical.choose exists_globalJ_near_both_cleanCircles

/-- A fixed global smooth compatible structure selected from that construction. -/
def globalStructure : SmoothAlmostComplexStructure I₃ TrineProduct :=
  Classical.choose (Classical.choose_spec exists_globalJ_near_both_cleanCircles)

private theorem globalStructure_spec :
    cleanCircle ⊆ globalTube ∧ closure (globalTube : Set TrineProduct) ⊆ fullTarget ∧
      Disjoint (globalTube : Set TrineProduct) (swapLast '' (globalTube : Set TrineProduct)) ∧
      trineProductForm.Compatible globalStructure ∧
      (∀ (z : ambientDomain), ambientMap z ∈ globalTube → ∀ (v : TangentSpace IS z),
        globalStructure (ambientMap z) (mfderiv IS I₃ ambientMap z v)=
          mfderiv IS I₃ ambientMap z (fullLinearJ v)) ∧
      (∀ (z : ambientDomain), ambientMap z ∈ globalTube → ∀ (v : TangentSpace IS z),
        globalStructure (otherAmbientMap z) (mfderiv IS I₃ otherAmbientMap z v)=
          mfderiv IS I₃ otherAmbientMap z (fullLinearJ v)) :=
  Classical.choose_spec (Classical.choose_spec exists_globalJ_near_both_cleanCircles)

theorem cleanCircle_subset_globalTube : cleanCircle ⊆ globalTube := globalStructure_spec.1

theorem globalTube_disjoint_swap :
    Disjoint (globalTube : Set TrineProduct) (swapLast '' (globalTube : Set TrineProduct)) :=
  globalStructure_spec.2.2.1

theorem globalStructure_compatible : trineProductForm.Compatible globalStructure :=
  globalStructure_spec.2.2.2.1

theorem globalStructure_transport (z : ambientDomain) (hz : ambientMap z ∈ globalTube)
    (v : TangentSpace IS z) :
    globalStructure (ambientMap z) (mfderiv IS I₃ ambientMap z v)=
      mfderiv IS I₃ ambientMap z (fullLinearJ v) :=
  globalStructure_spec.2.2.2.2.1 z hz v

theorem globalStructure_other_transport (z : ambientDomain) (hz : ambientMap z ∈ globalTube)
    (v : TangentSpace IS z) :
    globalStructure (otherAmbientMap z) (mfderiv IS I₃ otherAmbientMap z v)=
      mfderiv IS I₃ otherAmbientMap z (fullLinearJ v) :=
  globalStructure_spec.2.2.2.2.2 z hz v

/-- The actual global smooth, compatible ordinary Floer datum. -/
def globalData (ε : ℝ) : StripData trineProductForm where
  hamiltonian := ⟨fun p : ℝ × TrineProduct ↦ globalHamiltonian ε p.2,
    (contMDiff_globalHamiltonian ε).comp contMDiff_snd⟩
  complexStructure := ContMDiffAlmostComplexStructureFamily.const
    (globalStructure.toContMDiff ⊤)
  tame := by
    intro t x v hv
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.tames_iff.mp globalStructure_compatible.tames x v hv
  invariant := by
    intro t x v w
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const,
      SmoothAlmostComplexStructure.toContMDiff_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.invariant_iff.mp globalStructure_compatible.invariant x v w

@[simp] theorem globalData_hamiltonian (ε t : ℝ) (x : TrineProduct) :
    (globalData ε).hamiltonian (t,x)=globalHamiltonian ε x := rfl

@[simp] theorem globalData_structure (ε t : ℝ) (x : TrineProduct) (v : TangentSpace I₃ x) :
    (globalData ε).complexStructure.tangentEndomorphism (t,x) v=globalStructure x v := by
  rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,globalData,
    ContMDiffAlmostComplexStructureFamily.freeze_const,
    SmoothAlmostComplexStructure.toContMDiff_apply]

end JainFirst.Pairwise.TrineAmbient
