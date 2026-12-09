module

public import JainFirst.Pairwise.NativeCylindricalAlignedWindow
public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindowContinuation

/-!
# Continuation confinement over the same aligned cylinder

A smooth parameter field in the retained Hilbert family gives an actual
continuation datum. Its Hamiltonian vanishes and its exterior projection
is the original standard one. The same rectangle contains every required
moving-boundary solution, including the concrete continuation joining any
two members of this single family.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalAlignedAdmissible

open Analysis Floer GraphTrace NativeFloerConfinement NativeCylindricalAdmissible
open NativeCylindricalOriginalEnds (AlignedEndReferences)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace ActualFamily

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
  {E : Type} [Fintype E] [DecidableEq E] {edge : E}
  {B : AlignedEndReferences E}
  {s : Finset E} {a : Dart E → Vec3}
  (F : ActualFamily W edge B s a)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "Rest" => (RD → UnitSphere)
local notation "π" =>
  cobordismFixedBoundary_planarProjection (N := Rest) (I := sphereProductModel RD)

/-- The constructed domain-dependent data have literally zero H. -/
theorem domainContinuation_hamiltonian_zero (b : ℝ × ℝ → HilbertParameters)
    (hb : ContDiff ℝ ∞ b) (z : ℝ × ℝ) (x : Target RD) :
    (F.domainContinuation b hb).hamiltonian (z, x) = 0 := by
  rw [(F.domainContinuation_readback b hb (b z) z rfl x).1]
  exact hamiltonian_zero F (b z) z.2 x

/-- The full two-variable continuation has the exact exterior projection
identity on the same rectangle selected before its parameter field. -/
theorem domainContinuation_exterior_J (b : ℝ × ℝ → HilbertParameters)
    (hb : ContDiff ℝ ∞ b) (z : ℝ × ℝ) (x : Target RD)
    (hx : x.1.1 ∉ commonWindow W) (v : TangentSpace (Model RD) x) :
    mvfderiv (Model RD) π x
        ((F.domainContinuation b hb).complexStructure.tangentEndomorphism (z, x) v) =
      Complex.I * mvfderiv (Model RD) π x v := by
  rw [F.domainContinuation_complexStructure]
  exact window_exterior_J F (b z) z.2 x hx v

/-- The native Hamiltonian vector field has zero planar projection for
the entire constructed continuation, including its whole exterior. -/
theorem domainContinuation_projection_H (b : ℝ × ℝ → HilbertParameters)
    (hb : ContDiff ℝ ∞ b) (z : ℝ × ℝ) (x : Target RD) :
    mvfderiv (Model RD) π x
      ((form RD).hamiltonianVectorField
        (fun y ↦ (F.domainContinuation b hb).hamiltonian (z, y)) x) = 0 := by
  rw [funext (domainContinuation_hamiltonian_zero F b hb z),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]

/-- Every moving-boundary solution for the actual smoothly varying
family lies in the same common rectangle.  The chosen complete endpoint
chords belong to the explicitly displayed members of this same family.
For this geometric bound no freezing premise on the parameter field is
needed; exact endpoint coefficient readbacks are given separately. -/
theorem domainContinuation_mem_commonWindow
    (b : ℝ × ℝ → HilbertParameters) (hb : ContDiff ℝ ∞ b)
    (bInput bOutput : HilbertParameters)
    (P' : Set ((UnitSphere × UnitSphere) × Rest)) (rest : Set Rest)
    (track : ChordInterval → ChordInterval)
    {input : HamiltonianChord (F.data bInput)
      (cobordismFixedBoundaryLower (movingProfile W (track chordFinish)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    {output : HamiltonianChord (F.data bOutput)
      (cobordismFixedBoundaryLower (movingProfile W (track chordStart)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : ContinuationStrip (F.domainContinuation b hb)
      (fun r ↦ cobordismFixedBoundaryLower (movingProfile W (track r)) P')
      (fun _ ↦ cobordismFixedBoundaryUpper hR rest) input.val output.val) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W := by
  apply native_continuation_mem_commonWindow W P' rest (F.domainContinuation b hb)
    (domainContinuation_exterior_J F b hb) _ track (F.data bInput) (F.data bOutput)
    (hamiltonian_zero F bInput) (hamiltonian_zero F bOutput) u
  exact fun z x _ ↦ domainContinuation_projection_H F b hb z x

/-- The concrete joining continuation has its original complete endpoint
data on both infinite collars and confines every full moving strip in the
same preselected rectangle, uniformly over both endpoint parameters. -/
theorem joiningContinuation_mem_commonWindow (bInput bOutput : HilbertParameters)
    (P' : Set ((UnitSphere × UnitSphere) × Rest)) (rest : Set Rest)
    (track : ChordInterval → ChordInterval)
    {input : HamiltonianChord (F.data bInput)
      (cobordismFixedBoundaryLower (movingProfile W (track chordFinish)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    {output : HamiltonianChord (F.data bOutput)
      (cobordismFixedBoundaryLower (movingProfile W (track chordStart)) P')
      (cobordismFixedBoundaryUpper hR rest)}
    (u : ContinuationStrip (F.joiningContinuation bOutput bInput)
      (fun r ↦ cobordismFixedBoundaryLower (movingProfile W (track r)) P')
      (fun _ ↦ cobordismFixedBoundaryUpper hR rest) input.val output.val) :
    ∀ p, (u.map p).1.1 ∈ commonWindow W :=
  domainContinuation_mem_commonWindow F _ _ bInput bOutput P' rest track u

end ActualFamily

end JainFirst.Pairwise.NativeCylindricalAlignedAdmissible
