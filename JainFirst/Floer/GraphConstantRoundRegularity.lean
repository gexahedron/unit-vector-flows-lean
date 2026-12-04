module

public import JainFirst.Floer.GraphConstantDiscRegularSection
public import JainFirst.Floer.GraphConstantRoundFactors
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.GraphConstantDiscRegularSection
import all JainFirst.Floer.GraphConstantRoundFactors
import all JainFirst.Native.SliceBlockGeometry

/-!
# Regular nonlinear sections of the actual inactive round factors

These constructions specialize the chart theorem to the literal trine
inclusion and round antidiagonal embedding. The boundary planes remain
their original embedded tangent images, and the support is the original
trine or coupled antidiagonal condition.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Every actual inactive trine point has a genuine smooth native
nonlinear CR section on the same constructed physical tube. -/
theorem exists_graphConstantTrineDiscRegularSection (hq : 2 < q) (p : TrineLevel) :
    Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) (graphConstantTrinePlanes p)
      triangleProductStructure (fun _ ↦ p.val) triangle 3) := by
  let : Nonempty TrineLevel := ⟨p⟩
  let e : F ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hTR := isLagrangianEmbedding_trineLevel.isTotallyRealEmbedding triangleProductStructure_tames
  have h := exists_graphConstantDiscRegularSection_of_totallyReal (I := triangleModel) (I' := Iₜ)
    (e.prodCongr (e.prodCongr e)) hq triangleProductStructure
    (Subtype.val : TrineLevel → TrineProduct) hTR p
  have hs : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [show graphConstantTrinePlanes p = (fun _ : ℂ ↦
    (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) p).range) from rfl]
  simpa [hs] using h

/-- Every actual inactive antidiagonal factor has its nonlinear CR
section on the original coupled tangent-plane completion. -/
theorem exists_graphConstantAntidiagonalDiscRegularSection (hq : 2 < q) (p : UnitSphere) :
    Nonempty (GraphDiscRegularSection (I := I₂) (p := (q : ℝ≥0∞)) (graphConstantAntidiagonalPlanes p)
      (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
      (fun _ ↦ (p, -p)) {x | x.2 = -x.1} 2) := by
  have hTR := isLagrangianEmbedding_antidiagonal.isTotallyRealEmbedding
    graphAntidiagonalRoundStructure_tames
  let e : F ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have h := exists_graphConstantDiscRegularSection_of_totallyReal (I := I₂)
    (e.prodCongr e) hq (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
    (fun x : UnitSphere ↦ (x, -x)) hTR p
  have hs : range (fun x : UnitSphere ↦ (x, -x)) = {x : UnitSphere × UnitSphere | x.2 = -x.1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  rw [show graphConstantAntidiagonalPlanes p = (fun _ : ℂ ↦
    (mfderiv (𝓡 2) I₂ (fun x : UnitSphere ↦ (x, -x)) p).range) from rfl]
  simpa [hs] using h

end JainFirst.NativeInterface.V2
