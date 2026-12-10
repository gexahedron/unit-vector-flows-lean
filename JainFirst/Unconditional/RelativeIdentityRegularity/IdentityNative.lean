module

public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The literal identity continuation equation

The identity datum retains the entire original strip datum, including its
almost complex structure. Its maps, full ordered endpoint paths, energy
density and off-shell residual are unchanged. These identities apply to
stationary solutions as well as nonstationary ones.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- No source, Hamiltonian or full-path convention changes at the identity
face. This equality is valid off shell. -/
theorem identity_timeDerivative (A : StripData form) (m : C(Square, M)) (z : Point) :
    continuationTimeDerivative (ContinuationData.ofStripData A) m z =
      stripTimeDerivative A m z := rfl

/-- The continuation and ordinary energy densities are literally equal. -/
theorem identity_density (A : StripData form) (m : C(Square, M)) (z : Point) :
    continuationDensity (ContinuationData.ofStripData A) m z =
      stripDensity A m z := rfl

/-- Pulling the selected complex structure back along the time projection
retains its complete tangent endomorphism at every physical point. -/
theorem identity_complexStructure (A : StripData form) (z : Point) (x : M) :
    (ContinuationData.ofStripData A).complexStructure.tangentEndomorphism (z,x) =
      A.complexStructure.tangentEndomorphism (z.2,x) := by
  simp only [ContinuationData.ofStripData,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp,
    ContMDiffAlmostComplexStructureFamily.ofContMDiff,
    ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]

/-- The full nonlinear residual agrees before imposing either equation. -/
theorem identity_residual (A : StripData form) (m : C(Square, M)) (z : Point) :
    continuationNativeResidual (ContinuationData.ofStripData A) m z =
      stripResidual A m z := by
  simp only [continuationNativeResidual, stripResidual,
    identity_timeDerivative, identity_complexStructure]

/-- Read an arbitrary native identity solution as an ordinary strip with
exactly the same complete input and output chords. No index, nonstationarity
or energy bound is imposed. -/
def identityToStrip {A : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (ContinuationData.ofStripData A)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) : Strip A input output where
  map := u.map
  atOutput := u.atOutput
  atInput := u.atInput
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation z hz := by
    change stripResidual A u.map z = 0
    rw [← identity_residual]
    exact u.equation z hz
  finiteEnergy := u.finiteEnergy

@[simp] theorem identityToStrip_map {A : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (ContinuationData.ofStripData A)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) :
    (identityToStrip u).map = u.map := rfl

@[simp] theorem identityToStrip_toContinuation {A : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (ContinuationData.ofStripData A)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) :
    (identityToStrip u).toContinuation = u := by
  cases u
  rfl

@[simp] theorem toContinuation_identityToStrip {A : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output) :
    identityToStrip u.toContinuation = u := by
  cases u
  rfl

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On the same weighted tube, the complete principal coefficient retains
the selected almost complex structure at every displacement. -/
theorem identity_principal {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes) (A : StripData form)
    (z : Point) (x : E) :
    S.continuationPrincipalInFrame (ContinuationData.ofStripData A) z x =
      S.pairPrincipalInFrame A z x := by
  classical
  simp only [SpatialStripTube.continuationPrincipalInFrame,
    SpatialStripTube.pairPrincipalInFrame, identity_complexStructure]

/-- The zeroth coefficient, including the original Hamiltonian term, is
unchanged in the same tube and at the same weight. -/
theorem identity_zeroth {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes) (A : StripData form)
    (z : Point) (x : E) :
    S.continuationZerothResidualInFrame (ContinuationData.ofStripData A) z x =
      S.pairZerothResidualInFrame A z x := by
  classical
  simp only [SpatialStripTube.continuationZerothResidualInFrame,
    SpatialStripTube.pairZerothResidualInFrame, identity_complexStructure]
  rfl

end JainFirst.Unconditional.RelativeIdentityRegularity
