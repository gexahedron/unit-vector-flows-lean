module

public import JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity
public import JainFirst.Pairwise.NativeCylindricalAdmissibleFamily

/-!
# Actual identity sections from the original cylindrical level certificate

The original selected witness and its common-weight certificate are retained.
The ambient form's nondegeneracy is discharged by the existing native product
symplectic theorem. The joint-section construction introduces no new analytic
premise and includes every ordinary solution, with no index restriction.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section CrossBlock

variable (D : Type) [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "form" => nativeLiftedCollarForm.prod (sphereProductForm D)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target)
  (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
  {L₀ L₁ : Set Target} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData form} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)


/-- The single original cylindrical witness, its weight certificate and
onto operator, with actual constructed identity sections on that witness. -/
def LevelConstructedIdentityFaceRegularity (δ : ℝ)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) : Prop :=
  ∃ C : CobordismFixedBoundarySpatialSectionData A
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
        (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame
        (CrossBlock.lower_mem_range D j₀ hRange₀ u)
        (CrossBlock.upper_mem_range D j₁ hRange₁ u)),
    MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).frame
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u)
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).reference C ∧
    Surjective C.linearization ∧
    ConstructedIdentityFaceRegularity u
      (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
      (CrossBlock.lower_mem_range D j₀ hRange₀ u)
      (CrossBlock.upper_mem_range D j₁ hRange₁ u) C

/-- All required producer data and native-form nondegeneracy are supplied
here; the only regularity input is the original cylindrical level result. -/
theorem levelConstructedIdentityFaceRegularity_of_levelRegular
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) {δ : ℝ}
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (hReg : CrossBlock.LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u) :
    LevelConstructedIdentityFaceRegularity D j₀ j₁ hRange₀ hRange₁ selection δ u := by
  obtain ⟨C,hCertificate,hOnto⟩ := hReg
  refine ⟨C,hCertificate,hOnto,?_⟩
  exact constructedIdentityFaceRegularity_of_surjective u
    (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).tube
    (CrossBlock.lower_mem_range D j₀ hRange₀ u)
    (CrossBlock.upper_mem_range D j₁ hRange₁ u) C
    (Pairwise.NativeCylindricalAdmissible.form_isSymplectic D).isNondegenerate hZero hOnto

end CrossBlock

end JainFirst.Unconditional.RelativeIdentityRegularity
