module

public import JainFirst.Floer.GraphConstantDiscMarkedConstruction
public import JainFirst.Floer.GraphConstantRoundFactors
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.GraphConstantDiscMarkedConstruction
import all JainFirst.Floer.GraphConstantRoundFactors
import all JainFirst.Native.SliceBlockGeometry

/-!
# Nonlinear marked zero charts for the actual inactive round factors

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
theorem exists_graphConstantTrineDiscMarkedSection (hq : 2 < q) (p : TrineLevel) :
    Nonempty (GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) (graphConstantTrinePlanes p 0)
      triangleProductStructure p.val triangle 3) := by
  let : Nonempty TrineLevel := ⟨p⟩
  let e : F ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hTR := isLagrangianEmbedding_trineLevel.isTotallyRealEmbedding triangleProductStructure_tames
  have h := exists_graphConstantDiscMarkedSection_of_totallyReal (I := triangleModel) (I' := Iₜ)
    (e.prodCongr (e.prodCongr e)) hq triangleProductStructure
    (Subtype.val : TrineLevel → TrineProduct) hTR p
  have hs : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  simpa only [graphConstantTrinePlanes, hs, Module.finrank_pi, Module.finrank_self,
    Fintype.card_fin, mul_one, Nat.cast_ofNat] using h

/-- Every actual inactive antidiagonal factor has its nonlinear CR
section on the original coupled tangent-plane completion. -/
theorem exists_graphConstantAntidiagonalDiscMarkedSection (hq : 2 < q) (p : UnitSphere) :
    Nonempty (GraphConstantDiscMarkedSection (I := I₂) (p := (q : ℝ≥0∞)) (graphConstantAntidiagonalPlanes p 0)
      (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
      (p, -p) {x | x.2 = -x.1} 2) := by
  have hTR := isLagrangianEmbedding_antidiagonal.isTotallyRealEmbedding
    graphAntidiagonalRoundStructure_tames
  let e : F ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have h := exists_graphConstantDiscMarkedSection_of_totallyReal (I := I₂)
    (e.prodCongr e) hq (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
    (fun x : UnitSphere ↦ (x, -x)) hTR p
  have hs : range (fun x : UnitSphere ↦ (x, -x)) = {x : UnitSphere × UnitSphere | x.2 = -x.1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  simpa [graphConstantAntidiagonalPlanes, hs] using h

end JainFirst.NativeInterface.V2
