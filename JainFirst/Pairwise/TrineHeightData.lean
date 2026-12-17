module

public import JainFirst.Pairwise.TrineEndpointHessian
public import JainFirst.Pairwise.TrineReversalFreeness
public import JainFirst.Native.SphereProductAntipodalStructure
import all JainFirst.Pairwise.TrineAmbientOtherCircle

/-!
# Round trine data for the first-sphere height

The round product structure itself satisfies the two required symmetries.
Together with the first-sphere height it gives a concrete native strip
datum and its literal antipodal reversal. The same reversal construction
applies to any prescribed height datum with an anti-invariant structure.
No assertion of generic regularity is made here.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The height is globally smooth, without a cutoff. -/
theorem contMDiff_firstSphereHeightHamiltonian (ε : ℝ) :
    ContMDiff I₃ 𝓘(ℝ) ∞ (firstSphereHeightHamiltonian ε) :=
  contMDiff_const.mul ((contMDiff_sphereCoordinate 0).comp contMDiff_fst)

/-- The first-sphere height is unchanged by the last-factor permutation. -/
theorem firstSphereHeightHamiltonian_swapLast (ε : ℝ) (p : TrineProduct) :
    firstSphereHeightHamiltonian ε (swapLast p) = firstSphereHeightHamiltonian ε p := rfl

/-- The first-sphere height is odd under the simultaneous antipode. -/
theorem firstSphereHeightHamiltonian_antipode (ε : ℝ) (p : TrineProduct) :
    firstSphereHeightHamiltonian ε (ambientAntipode p) =
      -firstSphereHeightHamiltonian ε p := by
  change -ε * (-(p.1 : Vec3) 0) = -(-ε * (p.1 : Vec3) 0)
  ring

/-- The actual product-round structure commutes with the factor swap. -/
theorem triangleProductStructure_swapLast (p : TrineProduct) (v : TangentSpace I₃ p) :
    triangleProductStructure (swapLast p) (mfderiv I₃ I₃ swapLast p v) =
      mfderiv I₃ I₃ swapLast p (triangleProductStructure p v) := by
  rw [triangleProductStructure_round_apply, swapLast_derivative,
    swapLast_derivative, triangleProductStructure_round_apply]
  rfl

/-- A concrete native height datum with the round structure at every time. -/
def heightData (ε : ℝ) : StripData trineProductForm where
  hamiltonian := ⟨fun p : ℝ × TrineProduct ↦ firstSphereHeightHamiltonian ε p.2,
    (contMDiff_firstSphereHeightHamiltonian ε).comp contMDiff_snd⟩
  complexStructure := ContMDiffAlmostComplexStructureFamily.const
    (triangleProductStructure.toContMDiff ⊤)
  tame := by
    intro t x v hv
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.tames_iff.mp triangleProductStructure_compatible.tames x v hv
  invariant := by
    intro t x v w
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const,
      SmoothAlmostComplexStructure.toContMDiff_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    exact SmoothTwoForm.invariant_iff.mp triangleProductStructure_compatible.invariant x v w

@[simp] theorem heightData_hamiltonian (ε t : ℝ) (p : TrineProduct) :
    (heightData ε).hamiltonian (t, p) = firstSphereHeightHamiltonian ε p := rfl

@[simp] theorem heightData_structure (ε t : ℝ) (p : TrineProduct)
    (v : TangentSpace I₃ p) :
    (heightData ε).complexStructure.tangentEndomorphism (t, p) v =
      triangleProductStructure p v := by
  rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply, heightData,
    ContMDiffAlmostComplexStructureFamily.freeze_const,
    SmoothAlmostComplexStructure.toContMDiff_apply]

/-- The concrete datum is anti-invariant at every point and strip time. -/
theorem heightData_anti (ε t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p) :
    (heightData ε).complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          ((heightData ε).complexStructure.tangentEndomorphism (t, p) v) := by
  rw [heightData_structure, heightData_structure]
  exact triangleProductStructure_antipode p v

/-- The concrete datum is invariant under the last-factor permutation. -/
theorem heightData_swapLast (ε t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p) :
    (heightData ε).complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          ((heightData ε).complexStructure.tangentEndomorphism (t, p) v) := by
  rw [heightData_structure, heightData_structure]
  exact triangleProductStructure_swapLast p v

/-- Native antipodal reversal for any prescribed anti-invariant height datum. -/
def prescribedHeightReversal (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hJ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
        (mfderiv I₃ I₃ ambientAntipode p v) =
          -mfderiv I₃ I₃ ambientAntipode p
            (D.complexStructure.tangentEndomorphism (t, p) v)) :
    StripAntiSymmetry D globalTrine globalEquators :=
  StripAntiSymmetry.ofOddHamiltonian D globalTrine globalEquators
    ⟨ambientAntipode, contMDiff_ambientAntipode⟩ ambientAntipode_twice
    ambientAntipode_globalTrine ambientAntipode_globalEquators ambientAntipode_antiForm
    hJ (by intro t p; rw [hH, hH]; exact firstSphereHeightHamiltonian_antipode ε p)

/-- All reversal hypotheses hold for the actual round height datum. -/
def heightData_reversal (ε : ℝ) :
    StripAntiSymmetry (heightData ε) globalTrine globalEquators :=
  prescribedHeightReversal ε (heightData ε) (heightData_hamiltonian ε) (heightData_anti ε)

/-- Reversal has no fixed native chord for the round height datum. -/
theorem heightData_chord_ne_self (ε : ℝ)
    (x : HamiltonianChord (heightData ε) globalTrine globalEquators) :
    (heightData_reversal ε).chord x ≠ x :=
  (heightData_reversal ε).chord_ne_self ambientAntipode_ne_self x

/-- No reversed native height strip is a longitudinal translate of itself. -/
theorem heightData_strip_not_translation (ε : ℝ)
    {input output : HamiltonianChord (heightData ε) globalTrine globalEquators}
    (u : Strip (heightData ε) input output) :
    ¬ ∃ a : ℝ, ∀ s t, ((heightData_reversal ε).strip u).map
      (stripParameter s, t) = u.map (stripParameter (s + a), t) :=
  (heightData_reversal ε).strip_not_translation ambientAntipode_ne_self u

end JainFirst.Pairwise.TrineAmbient
