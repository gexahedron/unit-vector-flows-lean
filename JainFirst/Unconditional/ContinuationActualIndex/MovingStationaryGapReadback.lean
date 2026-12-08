module
public import JainFirst.Unconditional.ContinuationActualIndex.StationaryGapReadback
public import JainFirst.Unconditional.ContinuationActualIndex.PhysicalFrozenPrincipalComputed
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMeasuredEndTrace
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The literal constant physical frame from the selected taper at a
stationary endpoint reads the original full-width chord spectrum. -/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeInterface NativeInterface.V2 StripGluing
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3000000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Square" => ChordInterval × ChordInterval
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "endFace" d:max => ite (d = true) chordFinish chordStart

/-- Use the exact reference retained chord in its original spectral
norm, then compare into the original physical frame at this end.
The boundary memberships are the original normalized trace readback. -/
theorem retainedMovingStationaryEnd_signedTests_of_originalSpectra
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u))
    (A : StripData ωE) {L₀ L₁ : Set Target} (g : Chord A L₀ L₁) {gap : ℝ}
    (lower upper : BraneData I Target)
    (hSpec : EndSpectralRealization A lower upper (fun _ x ↦ x) g gap)
    (hCentre : u (endFace d,chordStart) = g.val chordStart)
    (Q₀ Q₁ : Submodule ℝ Fibre) :
    let x := u (endFace d,chordStart)
    let E := retainedMovingPhysicalVerticalFrame W forward u F (endFace d,chordStart)
    let J (t : ℝ) := ((ContinuationData.ofStripData A).targetStructure (0,t) x).transport
      E.symm.toLinearEquiv
    (∀ a, Continuous (shiftGenerator J a)) →
    (∀ w ∈ Q₀, lower.TangentAt x (E w)) →
    (∀ w ∈ Q₁, upper.TangentAt x (E w)) →
    let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
    ∀ a, |a| < gap → TransverseChordPlanes (shiftGenerator J a) Q₀ Q₁ := by
  dsimp only
  intro hJₛ hQ₀ hQ₁
  let x := u (endFace d,chordStart)
  let E : Fibre ≃L[ℝ] Fibre :=
    retainedMovingPhysicalVerticalFrame W forward u F (endFace d,chordStart)
  let J (t : ℝ) := ((ContinuationData.ofStripData A).targetStructure (0,t) x).transport
    E.symm.toLinearEquiv
  let e : Fibre ≃L[ℝ] TangentSpace I (g.val chordStart) := E
  let G (t : ℝ) : Fibre ≃L[ℝ] TangentSpace I (g.val (chordParameter t)) := E
  have hG (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) (w : Fibre) :
      G t w = tangentSpaceCast I (g.val chordStart) (g.val (chordParameter t)) (e w) := rfl
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : g.val (chordParameter t) = x :=
    (hSpec.1 t ht).trans hCentre.symm
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (w : Fibre) : G t (J t w) =
      A.complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) (G t w) := by
    change E (J t w) = (A.complexStructure.tangentEndomorphism (t,g.val (chordParameter t)) (E w) : Fibre)
    rw [show J t w = E.symm (((ContinuationData.ofStripData A).targetStructure (0,t) x) (E w)) from rfl,
      E.apply_symm_apply, ContinuationData.targetStructure_apply]
    simpa only [ContinuationData.ofStripData, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp, ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using
      (congrArg (fun y : Target ↦ (A.complexStructure.tangentEndomorphism (t,y) (E w) : Fibre))
        (hg t ht).symm)
  have hLo (w : Fibre) (hw : w ∈ Q₀) :
      lower.TangentAt (g.val (chordParameter 0)) (G 0 w) := by
    change lower.TangentAt (g.val (chordParameter 0)) (E w)
    rw [hg 0 ⟨le_rfl,zero_le_one⟩]
    exact hQ₀ w hw
  have hHi (w : Fibre) (hw : w ∈ Q₁) :
      upper.TangentAt (g.val (chordParameter 1)) (G 1 w) := by
    change upper.TangentAt (g.val (chordParameter 1)) (E w)
    rw [hg 1 ⟨zero_le_one,le_rfl⟩]
    exact hQ₁ w hw
  exact transverse_actualStationaryEnd_of_retainedGap lower upper g hSpec
    e G hG J hJ hJₛ Q₀ Q₁ hLo hHi

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingStationaryEnd_signedTests_of_originalSpectra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingStationaryEnd_signedTests_of_originalSpectra

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
