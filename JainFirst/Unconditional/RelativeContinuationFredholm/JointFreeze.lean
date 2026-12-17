module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionJointReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenReadout
import all JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionHamiltonian

/-! Exact finite-symbol comparison at a parameter of the same physical
readout. The equality of Hamiltonians is required at the actual source
clock for all displaced target points, so equality passes through the
Hamiltonian vector field and the complete state derivative. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M A X P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => ℝ × ℝ
local notation "Jet" => X × (Point →L[ℝ] X)

/-- At the unchanged reference parameter the moving source and fibre
differentials equal those of the literal reference readout. -/
theorem jointCoefficients_atReference_eq_selected
    (D : P → ContinuationData form)
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a : P) (b : HilbertParameters)
    (i : M → A) (normalize : A → M)
    (joint : P × (X × E) → A) (hjoint : ContDiff ℝ ∞ joint)
    (q : X × E → A) (clock : X → Point)
    (hReference : (fun p : X × E ↦ joint (a,p)) = q)
    (hStructure : (D a).complexStructure = D₀.complexStructure)
    (ξ : Jet)
    (hHamiltonian : ∀ y, (D a).hamiltonian (clock ξ.1,y) =
      (family.data b).hamiltonian (clock ξ.1,y))
    (x : E) :
    jointPrincipal joint clock (parameterAmbientStructure i normalize D) (a,ξ,x) =
      principal q clock (continuationSpatialAmbientStructure i normalize D₀.complexStructure) (b,ξ,x) ∧
    jointZeroth joint clock (parameterAmbientStructure i normalize D)
        (parameterAmbientHamiltonian i normalize D) (a,ξ,x) =
      zeroth q clock (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
        (selectedContinuationAmbientHamiltonian i normalize family) (b,ξ,x) := by
  rw [jointPrincipal_atParameter joint hjoint, jointZeroth_atParameter joint hjoint, hReference]
  have hJ (y : A) :
      parameterAmbientStructure i normalize D ((a,clock ξ.1),y) =
        continuationSpatialAmbientStructure i normalize D₀.complexStructure (clock ξ.1,y) := by
    simp only [parameterAmbientStructure,hStructure]
  have hH (y : A) :
      parameterAmbientHamiltonian i normalize D ((a,clock ξ.1),y) =
        selectedContinuationAmbientHamiltonian i normalize family ((b,clock ξ.1),y) := by
    have h := funext hHamiltonian
    unfold parameterAmbientHamiltonian selectedContinuationAmbientHamiltonian
      continuationSpatialAmbientHamiltonian
    rw [h]
  constructor
  · simp only [parameterPrincipal,principal,sourceAmbient,featureValue,hJ]
  · simp only [parameterZeroth,zeroth,sourceAmbient,featureValue,hJ,hH]

end JainFirst.Unconditional.RelativeContinuationFredholm
