module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindowFamily
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Actual same-family continuation data and their common window

A smooth map from the full strip domain to the retained Hilbert parameter
space produces genuine compatible continuation data.  Joint smoothness is
proved from the constructed family's joint tangent-section smoothness.
The original Hamiltonian is retained.  For the actual cylindrical family
it is zero, and the proved exterior projection identity remains exact.

The construction also joins any two members of this same family with
literal ordinary end coefficients for all transverse times: the output
member on `s ≤ 0` and the input member on `1 ≤ s`.  The complete original
Hamiltonian chords at those two ends are retained in the confinement
theorem.  No independently chosen baseline or regular endpoint datum is
identified with a family member here.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Analysis Floer GraphTrace Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

namespace Family

variable {D : Type} [Fintype D]
  {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
  {base : StripData (form D)} (F : Family D W base)

local instance : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Pull back the actual joint Hilbert family along a smooth parameter
field on the whole strip domain, retaining the complete original H. -/
def domainContinuation (b : ℝ × ℝ → HilbertParameters)
    (hb : ContDiff ℝ ∞ b) : ContinuationData (form D) where
  hamiltonian := (ContinuationData.ofStripData base).hamiltonian
  complexStructure := ContMDiffAlmostComplexStructureFamily.ofContMDiff
    (fun q : (ℝ × ℝ) × Target D ↦
      (F.data (b q.1)).complexStructure.tangentEndomorphism (q.1.2, q.2))
    (by
      have h := F.jointSmooth
      unfold Floer.V4.JointStripComplexSmooth at h
      exact h.comp
        ((hb.contMDiff.comp contMDiff_fst).prodMk
          (((contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
            (Prod.snd : ℝ × ℝ → ℝ)).comp contMDiff_fst).prodMk contMDiff_snd)))
    (fun q v ↦ (F.data (b q.1)).complexStructure.tangentEndomorphism_apply_apply
      (q.1.2, q.2) v)
  tame z x v := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff, ContMDiffSection.coeFn_mk]
      using (F.data (b z)).tame z.2 x v
  invariant z x v w := by
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff, ContMDiffSection.coeFn_mk]
      using (F.data (b z)).invariant z.2 x v w

/-- Exact readback of the complete original Hamiltonian. -/
theorem domainContinuation_hamiltonian (b : ℝ × ℝ → HilbertParameters)
    (hb : ContDiff ℝ ∞ b) (z : ℝ × ℝ) (x : Target D) :
    (F.domainContinuation b hb).hamiltonian (z, x) = base.hamiltonian (z.2, x) := rfl

/-- Exact full tangent readback, not merely its planar projection. -/
theorem domainContinuation_complexStructure (b : ℝ × ℝ → HilbertParameters)
    (hb : ContDiff ℝ ∞ b) (z : ℝ × ℝ) (x : Target D) :
    (F.domainContinuation b hb).complexStructure.tangentEndomorphism (z, x) =
      (F.data (b z)).complexStructure.tangentEndomorphism (z.2, x) := by rfl

/-- Whenever the parameter field is an endpoint parameter, both actual
coefficients agree with that entire original endpoint datum. -/
theorem domainContinuation_readback (b : ℝ × ℝ → HilbertParameters)
    (hb : ContDiff ℝ ∞ b) (c : HilbertParameters) (z : ℝ × ℝ)
    (hz : b z = c) (x : Target D) :
    (F.domainContinuation b hb).hamiltonian (z, x) = (F.data c).hamiltonian (z.2, x) ∧
      (F.domainContinuation b hb).complexStructure.tangentEndomorphism (z, x) =
        (F.data c).complexStructure.tangentEndomorphism (z.2, x) := by
  constructor
  · rw [domainContinuation_hamiltonian, F.sameHamiltonian c]
  · rw [domainContinuation_complexStructure, hz]

/-- A concrete smooth path with the native output at the negative end
and the native input at the positive end. -/
def joiningParameter (output input : HilbertParameters) (z : ℝ × ℝ) :
    HilbertParameters :=
  output + Real.smoothTransition z.1 • (input - output)

theorem joiningParameter_smooth (output input : HilbertParameters) :
    ContDiff ℝ ∞ (joiningParameter output input) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)

theorem joiningParameter_output (output input : HilbertParameters)
    (z : ℝ × ℝ) (hz : z.1 ≤ 0) : joiningParameter output input z = output := by
  simp [joiningParameter, Real.smoothTransition.zero_of_nonpos hz]

theorem joiningParameter_input (output input : HilbertParameters)
    (z : ℝ × ℝ) (hz : 1 ≤ z.1) : joiningParameter output input z = input := by
  simp [joiningParameter, Real.smoothTransition.one_of_one_le hz]

/-- Actual compatible continuation data joining any two members of the
same preselected family; no further analytic existence premise occurs. -/
def joiningContinuation (output input : HilbertParameters) : ContinuationData (form D) :=
  F.domainContinuation (joiningParameter output input) (joiningParameter_smooth output input)

/-- The complete output datum is frozen on the entire negative collar,
at every real transverse time and every target point. -/
theorem joiningContinuation_output (output input : HilbertParameters)
    (s : ℝ) (hs : s ≤ 0) (t : ℝ) (x : Target D) :
    (F.joiningContinuation output input).hamiltonian ((s, t), x) =
        (F.data output).hamiltonian (t, x) ∧
      (F.joiningContinuation output input).complexStructure.tangentEndomorphism ((s, t), x) =
        (F.data output).complexStructure.tangentEndomorphism (t, x) :=
  F.domainContinuation_readback _ _ output (s, t)
    (joiningParameter_output output input (s, t) hs) x

/-- The complete input datum is frozen on the entire positive collar,
with the same all-time, full-tangent equality. -/
theorem joiningContinuation_input (output input : HilbertParameters)
    (s : ℝ) (hs : 1 ≤ s) (t : ℝ) (x : Target D) :
    (F.joiningContinuation output input).hamiltonian ((s, t), x) =
        (F.data input).hamiltonian (t, x) ∧
      (F.joiningContinuation output input).complexStructure.tangentEndomorphism ((s, t), x) =
        (F.data input).complexStructure.tangentEndomorphism (t, x) :=
  F.domainContinuation_readback _ _ input (s, t)
    (joiningParameter_input output input (s, t) hs) x

end Family

namespace ActualFamily

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR}
  {E : Type} [Fintype E] [DecidableEq E] {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {s : Finset E} {a : Dart E → Vec3}
  (F : ActualFamily W edge hRef upper hUpper s a)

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

end JainFirst.Pairwise.NativeCylindricalAdmissible
