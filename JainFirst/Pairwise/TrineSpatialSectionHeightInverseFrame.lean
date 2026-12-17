module

public import JainFirst.Pairwise.TrineSpatialResidualChordLinearizedFlow
public import JainFirst.Pairwise.TrineHeightFlowStructure
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy

/-!
# Literal Euclidean inverse-flow readout of the ordinary height chord

The Euclidean identification is chosen once from the round structure and
symplectic form at the actual physical point. In particular it is independent
of a strip ending there and independent of the chart used for that strip.
-/

@[expose] public noncomputable section

open Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "J₀" => triangleProductStructure
local notation "hω" => (SmoothTwoForm.IsSymplectic.isNondegenerate isSymplectic_trineProductForm)

theorem exists_trineSpatialRoundPointCoordinates (a : TrineProduct) :
    ∃ e : Fibre ≃L[ℝ] H,
      (∀ v : Fibre, e (J₀ a v) = Complex.I • e v) ∧
      (∀ v w : Fibre, (inner ℂ (e v) (e w)).im = trineProductForm.eval₂ a v w) := by
  let c := tangentSpaceCastModel I₃ a
  have hc := (triangleProductStructure_compatible.compatibleAt a).transport c.toLinearEquiv
  have hd : Module.finrank ℝ Fibre = 2 * 3 := by simp [TrineArcFibre]
  obtain ⟨e, he, hΩ⟩ := exists_compatible_euclidean_complex_equiv hc hd
  refine ⟨e, ?_, ?_⟩
  · intro v
    have hh := he v
    rw [AlmostComplexStructure.transport_apply] at hh
    change e (triangleProductStructure.almostComplexStructureAt a v) = _ at hh
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hh
    exact hh
  · intro v w
    have hh := hΩ v w
    rw [SymplecticForm.transport_apply, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at hh
    exact hh

/-- Fixed physical Euclidean coordinates at the round end point. -/
def trineSpatialRoundPointCoordinates (a : TrineProduct) : Fibre ≃L[ℝ] H :=
  Classical.choose (exists_trineSpatialRoundPointCoordinates a)

theorem trineSpatialRoundPointCoordinates_complex (a : TrineProduct) (v : Fibre) :
    trineSpatialRoundPointCoordinates a (J₀ a v) =
      Complex.I • trineSpatialRoundPointCoordinates a v :=
  (Classical.choose_spec (exists_trineSpatialRoundPointCoordinates a)).1 v

theorem trineSpatialRoundPointCoordinates_area (a : TrineProduct) (v w : Fibre) :
    (inner ℂ (trineSpatialRoundPointCoordinates a v) (trineSpatialRoundPointCoordinates a w)).im =
      trineProductForm.eval₂ a v w :=
  (Classical.choose_spec (exists_trineSpatialRoundPointCoordinates a)).2 v w

/-- At each of the four physical chord points the actual chosen height field
vanishes on the entire real time line. -/
theorem trineSpatialHeightChords_rest
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (other input : Bool) (t : ℝ) :
    chordVectorField D t (globalArcEndPoint other input) = 0 := by
  simp only [chordVectorField, hH]
  exact firstSphereHeight_vectorField_endpoint ε other input

/-- The actual inverse time map expressed as a continuous linear equiv in
the preferred native tangent model. -/
def trineSpatialInverseFlowEquiv (D : StripData trineProductForm) (a : TrineProduct) (t : ℝ) :
    Fibre ≃L[ℝ] Fibre :=
  ((tangentSpaceCastModel I₃ (chordFlow D 0 t a)).symm.trans
    (chordFlowTangentTransport D hω a t).symm).trans (tangentSpaceCastModel I₃ a)

/-- Fixing the actual rest point identifies the declared equivalence with
the differential of the true inverse time map at that point. -/
theorem trineSpatialInverseFlowEquiv_apply (D : StripData trineProductForm) (a : TrineProduct)
    (hRest : ∀ t, chordVectorField D t a = 0) (t : ℝ) (v : Fibre) :
    trineSpatialInverseFlowEquiv D a t v = mfderiv I₃ I₃ (chordFlow D t 0) a v := by
  have hFix : chordFlow D 0 t a = a :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth D hω).of_le (by simp)) hRest 0 t
  change (chordFlowTangentTransport D hω a t).symm
    ((tangentSpaceCastModel I₃ (chordFlow D 0 t a)).symm v) = _
  rw [chordFlowTangentTransport_symm_apply, hFix]
  rfl

/-- The actual inverse time differential preserves the specific native
symplectic form of the resting chord. -/
theorem trineSpatialInverseFlowEquiv_area (D : StripData trineProductForm) (a : TrineProduct)
    (hRest : ∀ t, chordVectorField D t a = 0) (t : ℝ) (v w : Fibre) :
    trineProductForm.eval₂ a (trineSpatialInverseFlowEquiv D a t v)
      (trineSpatialInverseFlowEquiv D a t w) = trineProductForm.eval₂ a v w := by
  have hf : chordFlow D t 0 a = a :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth D hω).of_le (by simp)) hRest t 0
  have he : trineProductForm.eval₂ (chordFlow D t 0 a)
      (mfderiv I₃ I₃ (chordFlow D t 0) a v)
      (mfderiv I₃ I₃ (chordFlow D t 0) a w) = trineProductForm.eval₂ a v w := by
    have h := congrArg (fun α : RoughForm I₃ TrineProduct ℝ 2 ↦ α a ![v, w])
      (chordFlow_mpullback D isSymplectic_trineProductForm t 0)
    simp only [mpullback_apply] at h
    simp only [SmoothBundleForm.eval₂_apply]
    convert h using 2
    ext i
    fin_cases i <;> simp
  rw [trineSpatialInverseFlowEquiv_apply D a hRest, trineSpatialInverseFlowEquiv_apply D a hRest]
  rw [hf] at he
  exact he

/-- The actual inverse time differential of the prescribed height is complex
for the physical round structure at the chosen chord. -/
theorem trineSpatialInverseFlowEquiv_complex (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (a : TrineProduct) (hRest : ∀ t, chordVectorField D t a = 0) (t : ℝ) (v : Fibre) :
    trineSpatialInverseFlowEquiv D a t (J₀ a v) = J₀ a (trineSpatialInverseFlowEquiv D a t v) := by
  have hf : chordFlow D t 0 a = a :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth D hω).of_le (by simp)) hRest t 0
  have he := prescribedHeight_chordFlow_roundStructure D ε hH t 0 a v
  rw [hf] at he
  rw [trineSpatialInverseFlowEquiv_apply D a hRest, trineSpatialInverseFlowEquiv_apply D a hRest]
  exact he.symm

/-- Smoothness is of the true inverse equivalences in operator norm. -/
theorem contDiff_trineSpatialInverseFlowEquiv (D : StripData trineProductForm) (a : TrineProduct)
    (hRest : ∀ t, chordVectorField D t a = 0) :
    ContDiff ℝ ∞ (fun t ↦ (trineSpatialInverseFlowEquiv D a t).toContinuousLinearMap) := by
  have he : (fun t ↦ (trineSpatialInverseFlowEquiv D a t).toContinuousLinearMap) =
      trineSpatialInverseFlowDifferential D a := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    exact trineSpatialInverseFlowEquiv_apply D a hRest t v
  rw [he]
  exact contDiff_trineSpatial_chordFlow_inverse D a hRest

end JainFirst.Pairwise.TrineAmbient
