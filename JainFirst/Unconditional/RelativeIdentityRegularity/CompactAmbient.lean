module

public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.ContinuationCore

/-!
# Ambient coefficients for the compact identity face

Slice the ambient vector field of the length-independent continuation
datum at zero length. This works for the protected empty stage as well
as for the selected auxiliary sphere stages.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {D : Type} [Fintype D]
local notation "Target" => D → UnitSphere
local notation "Ambient" => D → Vec3
local notation "Model" => sphereProductModel D
local notation "incl" => sphereProductInclusion D
local notation "compactForm" => sphereProductForm D

/-- The extension of the selected complex structure is smooth at the
actual sphere product. -/
theorem compact_spatial_structure (A : StripData (sphereProductForm D))
    (t : ℝ) (x : Target) :
    ContDiffAt ℝ 1 (roundSpatialAmbientStructure D A.complexStructure) (t,incl x) := by
  have hmem : (t,incl x) ∈ (univ ×ˢ (sphereProductAmbientOpen D : Set Ambient)) :=
    ⟨mem_univ t, sphereProductInclusion_mem_ambientOpen D x⟩
  exact ((contDiffOn_roundSpatialAmbientStructure D A.complexStructure).contDiffAt
    ((isOpen_univ.prod (sphereProductAmbientOpen D).isOpen).mem_nhds hmem)).of_le
    (by exact_mod_cast le_top)

/-- The included Hamiltonian field of the original strip datum admits
a smooth local extension at every point, with the original sign. -/
theorem compact_spatial_hamiltonian (A : StripData (sphereProductForm D)) :
    ∃ X : ℝ × Ambient → Ambient,
      (∀ t x, X (t,incl x) = mfderiv Model 𝓘(ℝ, Ambient) incl x
        ((compactForm).hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x)) ∧
      ∀ t x, ContDiffAt ℝ 1 X (t,incl x) := by
  let K := (ContinuationData.ofStripData A).hamiltonian
  let V := continuationSpatialAmbientHamiltonian (form := compactForm) incl (sphereProductNormalize D) K
  let e (q : ℝ × Ambient) : (ℝ × ℝ) × Ambient := ((0,q.1),q.2)
  have he : ContDiff ℝ ∞ e := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  refine ⟨V ∘ e,?_,?_⟩
  · intro t x
    exact continuationSpatialAmbientHamiltonian_apply_inclusion (form := compactForm) incl
      (sphereProductNormalize D) K (sphereProductNormalize_inclusion D) (0,t) x
  · intro t x
    have hc : ContDiffOn ℝ ∞ V (univ ×ˢ (sphereProductAmbientOpen D : Set Ambient)) :=
      contDiffOn_continuationSpatialAmbientHamiltonian incl (sphereProductNormalize D)
        (sphereProductForm_isSymplectic D).isNondegenerate (sphereProductInclusion_contMDiff D)
        (contMDiffOn_sphereProductNormalize D) K
    have hm : e (t,incl x) ∈ (univ ×ˢ (sphereProductAmbientOpen D : Set Ambient)) :=
      ⟨mem_univ _, sphereProductInclusion_mem_ambientOpen D x⟩
    exact ((hc.contDiffAt
      ((isOpen_univ.prod (sphereProductAmbientOpen D).isOpen).mem_nhds hm)).comp
      (t,incl x) he.contDiffAt).of_le (by simp)

end JainFirst.Unconditional.RelativeIdentityRegularity
