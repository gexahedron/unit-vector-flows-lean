module

public import JainFirst.Pairwise.NativeVertexCompletedCharacter
public import JainFirst.Pairwise.TrineHeightIsolatedSymmetries
public import JainFirst.Pairwise.TrineGlobalCoefficients
import all JainFirst.Pairwise.TrineHeightIsolatedSymmetries
import all JainFirst.Pairwise.NativeVertexSwapDegrees

/-!
# Complete native height counts under the physical factor swap

Both transformations are the actual strip symmetries of the prescribed height
datum. Their action is taken on the entire isolated translation quotient. The
completed character supplies the endpoint unit; degree covariance is not an
extra hypothesis. The only count assumptions are its two summability conditions.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights DiscreteLaurentCounts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Retain the same geometric reversal and change only the proved-equal
boundary descriptions. Its underlying physical map is unchanged by definition. -/
def nativeHeightAntiSymmetry {D : StripData trineProductForm}
    (A : StripAntiSymmetry D globalTrine globalEquators) :
    StripAntiSymmetry D (nativeLabels false) (nativeLabels true) where
  map := A.map
  involutive := A.involutive
  lower := by simpa only [globalTrine_eq_nativeLabels] using A.lower
  upper := by simpa only [globalEquators_eq_nativeLabels] using A.upper
  antiForm := A.antiForm
  antiComplex := A.antiComplex
  hamiltonian := A.hamiltonian

variable (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t, p) v))

/-- The prescribed antipodal reversal on the original native boundary labels. -/
def nativeHeightReversal : StripAntiSymmetry D (nativeLabels false) (nativeLabels true) :=
  nativeHeightAntiSymmetry (prescribedHeightReversal ε D hH hρ)

/-- The prescribed reversal by the antipode followed by the factor swap. -/
def nativeHeightSwapReversal : StripAntiSymmetry D (nativeLabels false) (nativeLabels true) :=
  nativeHeightAntiSymmetry (prescribedHeightSwapReversal ε D hH hρ hP)

/-- The physical factor-swap image of the entire Hamiltonian chord path. -/
def nativeHeightSwappedChord
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :=
  (nativeHeightSwapReversal ε D hH hρ hP).chord
    ((nativeHeightReversal ε D hH hρ).chord x)

@[simp] theorem nativeHeightSwappedChord_apply
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) (t : ChordInterval) :
    (nativeHeightSwappedChord ε D hH hρ hP x).val t = swapLast (x.val t) := by
  change swapLast (ambientAntipode (ambientAntipode (x.val t))) = _
  rw [ambientAntipode_twice]

variable {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The existing ordinary double reversal on actual compactified strips. -/
def nativeHeightSwapStripHomeomorph :=
  (nativeHeightReversal ε D hH hρ).doubleReversalStripHomeomorph
    (input := input) (output := output) (nativeHeightSwapReversal ε D hH hρ hP)

@[simp] theorem nativeHeightSwapStripHomeomorph_map (u : Strip D input output)
    (z : ChordInterval × ChordInterval) :
    (nativeHeightSwapStripHomeomorph ε D hH hρ hP u).map z = swapLast (u.map z) := by
  rw [nativeHeightSwapStripHomeomorph, StripAntiSymmetry.doubleReversalStripHomeomorph_map]
  change swapLast (ambientAntipode (ambientAntipode (u.map z))) = _
  rw [ambientAntipode_twice]

/-- Naturality uses the whole actual signed square with its two boundary labels. -/
theorem nativeHeightSwapStripHomeomorph_polygonClass (u : Strip D input output) :
    (nativeHeightSwapStripHomeomorph ε D hH hρ hP u).polygonClass =
      nativeSwapLabelledClassMap u.polygonClass := by
  rw [Strip.polygonClass_eq_signedSquareClass, u.polygonClass_eq_signedSquareClass]
  change signedSquareClass nativeLabels false true
      (nativeHeightSwapStripHomeomorph ε D hH hρ hP u).map
      (nativeHeightSwapStripHomeomorph ε D hH hρ hP u).atLower
      (nativeHeightSwapStripHomeomorph ε D hH hρ hP u).atUpper =
    nativeSwapLabelledClassMap
      (signedSquareClass nativeLabels false true u.map u.atLower u.atUpper)
  unfold nativeSwapLabelledClassMap
  rw [signedSquareClass_map]
  have he : (nativeHeightSwapStripHomeomorph ε D hH hρ hP u).map =
      trineAmbientSwap.comp u.map :=
    ContinuousMap.ext (nativeHeightSwapStripHomeomorph_map ε D hH hρ hP u)
  simp only [he]
  rfl

/-- The factor swap on the complete native isolated carrier. -/
def nativeHeightSwapIsolated : IsolatedStrip input output ≃ₜ
    IsolatedStrip (nativeHeightSwappedChord ε D hH hρ hP input)
      (nativeHeightSwappedChord ε D hH hρ hP output) :=
  (nativeHeightReversal ε D hH hρ).doubleReversalIsolatedHomeomorph
    (nativeHeightSwapReversal ε D hH hρ hP)

/-- Every isolated orbit has the same literal factor-swap action on its
native labelled class. -/
theorem nativeHeightSwapIsolated_polygonClass (q : IsolatedStrip input output) :
    (nativeHeightSwapIsolated ε D hH hρ hP q).val.polygonClass =
      nativeSwapLabelledClassMap q.val.polygonClass := by
  have h (r : StripModuli input output) :
      ((nativeHeightReversal ε D hH hρ).doubleReversalModuliHomeomorph
        (nativeHeightSwapReversal ε D hH hρ hP) r).polygonClass =
          nativeSwapLabelledClassMap r.polygonClass := by
    induction r using Quotient.inductionOn with
    | h u =>
      rw [StripAntiSymmetry.doubleReversalModuliHomeomorph_mk,
        StripModuli.polygonClass_mk, StripModuli.polygonClass_mk]
      exact nativeHeightSwapStripHomeomorph_polygonClass ε D hH hρ hP u.val
  exact h q.val

end JainFirst.Pairwise.NativeTorusWeights
