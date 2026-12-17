module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients

/-! Read out the operator of K from coefficients of a second datum D(a) which agree
at a bounded longitudinal argument. This is the two-datum version of
parameterCoefficients_match_native. The horizontal derivative is still evaluated
in the physical coordinates of K. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open NativeRelativeContinuation NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => (ℝ × ℝ)
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))

namespace Coefficients

section FiniteReadout

variable {E A X P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (readout : X × E → A) (clock : X → Point)
variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance compactCompositionFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A retained finite readout and exact coefficient saturation identify both
coefficients of the original datum on every displacement in the same radius. -/
theorem exact_window_readout
    (S : SpatialStripTube I (M := M) δ planes)
    (i : M → A) (normalize : A → M) {O : Set A}
    (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize O)
    (hiO : MapsTo i univ O) (hleft : LeftInverse normalize i)
    (D : P → ContinuationData form) (χ : Point → X)
    (hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip) (hr : ContDiff ℝ ∞ readout)
    (K : ContinuationData form) (w : ℝ → ℝ) (hc : ∀ z ∈ Floer.closedStrip, clock (χ z) = (w z.1, z.2))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      readout (χ z, x) = i (S.tube (z, x)))
    (a : P)
    (hCap : ∀ (z : Point) (x : M),
      (D a).hamiltonian ((w z.1, z.2), x) = K.hamiltonian (z, x) ∧
      (D a).complexStructure.tangentEndomorphism ((w z.1, z.2), x) =
        K.complexStructure.tangentEndomorphism (z, x))
    {z : Point} (hz : z ∈ openStrip) {x : E} (hx : x ∈ ball 0 S.radius)
    (hI : Injective (vertical readout (χ z, x))) :
    let p := ((χ z, fderivWithin ℝ χ Floer.closedStrip z), x)
    parameterPrincipal readout clock (parameterAmbientStructure i normalize D) (a, p) =
        S.continuationPrincipalInFrame K z x ∧
      parameterZeroth readout clock (parameterAmbientStructure i normalize D)
        (parameterAmbientHamiltonian i normalize D) (a, p) =
        S.continuationZerothResidualInFrame K z x := by
  dsimp only
  let y := S.tube (z, x)
  let e := S.tube_frame z x hx
  let di : E →L[ℝ] A := mfderiv I 𝓘(ℝ, A) i y
  let z' : Point := (w z.1, z.2)
  let J := K.complexStructure.tangentEndomorphism (z, y)
  let XH := form.hamiltonianVectorField (fun p ↦ K.hamiltonian (z, p)) y
  let p : Jet(X) × E := ((χ z, fderivWithin ℝ χ Floer.closedStrip z), x)
  let ag := parameterAmbientStructure i normalize D
  let af := parameterAmbientHamiltonian i normalize D
  have hzC := Ioo_subset_Icc_self hz
  have hsrc : sourceAmbient readout clock p = (z', i y) := by
    change (clock (χ z), readout (χ z, x)) = _
    rw [hc z hzC, hRead z hzC x hx]
  have hJ (v : TangentSpace I y) : ag ((a, z'), i y) (di v) = di (J v) := by
    calc
      _ = di ((D a).complexStructure.tangentEndomorphism (z', y) v) :=
        continuationSpatialAmbientStructure_apply_inclusion i normalize (D a).complexStructure
          hO hi hN hiO hleft z' y v
      _ = _ := congrArg di (DFunLike.congr_fun (hCap z y).2 v)
  have hXH : af ((a, z'), i y) = di XH := by
    have h : (fun p ↦ (D a).hamiltonian (z', p)) = fun p ↦ K.hamiltonian (z, p) :=
      funext fun p ↦ (hCap z p).1
    calc
      _ = di (form.hamiltonianVectorField (fun p ↦ (D a).hamiltonian (z', p)) y) :=
        continuationSpatialAmbientHamiltonian_apply_inclusion i normalize (D a).hamiltonian hleft z' y
      _ = _ := congrArg (fun k : M → ℝ ↦ di (form.hamiltonianVectorField k y)) h
  have hVrt (v : E) : vertical readout (χ z, x) v = di (e.symm v) :=
    vertical_matches_frame readout S i hi χ hr hRead hzC hx v
  have hInv (v : TangentSpace I y) :
      cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x)) (di v) = e v :=
    inverse_matches_frame readout S i hi χ hr hRead hzC hx hI v
  have hHor (v : Point) : horizontal readout p v =
      di (mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z v) :=
    horizontal_matches_frame readout S i hi χ hχ hr hRead hz hx v
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left hx]
    change cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x))
      (ag ((a, (sourceAmbient readout clock p).1), (sourceAmbient readout clock p).2)
        (vertical readout (χ z, x) v)) = e (J (e.symm v))
    rw [hsrc, hVrt, hJ, hInv]
  · simp only [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hx]
    let dₛ := mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z (1, 0)
    let dₜ := mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z (0, 1)
    change cobordismFixedBoundary_smoothLeftInverse (vertical readout (χ z, x))
      (horizontal readout p (1, 0) +
        ag ((a, (sourceAmbient readout clock p).1), (sourceAmbient readout clock p).2)
          (horizontal readout p (0, 1) -
            af ((a, (sourceAmbient readout clock p).1), (sourceAmbient readout clock p).2))) =
      e (dₛ + J (dₜ - XH))
    rw [hsrc, hHor, hHor, hXH, ← map_sub, hJ, ← map_add, hInv]


end FiniteReadout
end Coefficients
end JainFirst.Pairwise.NativeRelativeContinuationSection
