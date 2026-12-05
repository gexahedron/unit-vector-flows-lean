module

public import JainFirst.Floer.GraphConstantDiscIntrinsicConstruction
public import JainFirst.Floer.GraphConstantRoundFactors
public import JainFirst.TiltedTorusRotations
import all JainFirst.Floer.GraphConstantRoundFactors
import all JainFirst.Native.SliceBlockGeometry

/-!
# Intrinsic evaluation for the actual inactive round factors

Each theorem chooses one regular constant section, retains its smooth
physical adapted coordinates, and proves the derivative of its literal
evaluation in the original trine or sphere chart is onto on that same
section's completed kernel. No analytic evaluation hypothesis is added.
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

local notation "F₂" => EuclideanSpace ℝ (Fin 2)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The exact physical real/complex value coordinates used for the
constant round factors. -/
def graphConstantDiscIntrinsicScalarEquiv : F₂ ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- An inactive trine section with its retained physical formulas and
genuine intrinsic rank at its original trine point. -/
theorem exists_graphConstantTrineDiscIntrinsicSection (hq : 2 < q) (p : TrineLevel) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞))
      (graphConstantTrinePlanes p 0) triangleProductStructure p.val triangle 3,
      Nonempty (GraphConstantDiscIntrinsicCoordinates (F := Fin 3 → ℝ)
        (graphConstantDiscIntrinsicScalarEquiv.prodCongr
          (graphConstantDiscIntrinsicScalarEquiv.prodCongr graphConstantDiscIntrinsicScalarEquiv))
        hq d) ∧
      Nonempty (GraphDiscNativeEvaluation Iₜ (Subtype.val : TrineLevel → TrineProduct)
        d.U d.map d.linearization) := by
  let : Nonempty TrineLevel := ⟨p⟩
  let e := graphConstantDiscIntrinsicScalarEquiv
  have hTR := isLagrangianEmbedding_trineLevel.isTotallyRealEmbedding triangleProductStructure_tames
  have h := exists_graphConstantDiscIntrinsicSection_of_totallyReal (I := triangleModel) (I' := Iₜ)
    (e.prodCongr (e.prodCongr e)) hq triangleProductStructure
    (Subtype.val : TrineLevel → TrineProduct) hTR p
  have hs : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hdim : (Module.finrank ℝ (Fin 3 → ℝ) : ℤ) = 3 := by simp
  dsimp only at h
  rw [hs, hdim] at h
  simpa only [graphConstantTrinePlanes, e] using h

/-- An inactive antidiagonal section with its exact coupled source and
genuine intrinsic rank in the original sphere chart. -/
theorem exists_graphConstantAntidiagonalDiscIntrinsicSection (hq : 2 < q) (p : UnitSphere) :
    ∃ d : GraphConstantDiscMarkedSection (I := I₂) (p := (q : ℝ≥0∞))
      (graphConstantAntidiagonalPlanes p 0)
      (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
      (p, -p) {x | x.2 = -x.1} 2,
      Nonempty (GraphConstantDiscIntrinsicCoordinates (F := F₂)
        (graphConstantDiscIntrinsicScalarEquiv.prodCongr graphConstantDiscIntrinsicScalarEquiv)
        hq d) ∧
      Nonempty (GraphDiscNativeEvaluation (𝓡 2) (fun x : UnitSphere ↦ (x, -x))
        d.U d.map d.linearization) := by
  have hTR := isLagrangianEmbedding_antidiagonal.isTotallyRealEmbedding
    graphAntidiagonalRoundStructure_tames
  let e := graphConstantDiscIntrinsicScalarEquiv
  have h := exists_graphConstantDiscIntrinsicSection_of_totallyReal (I := I₂)
    (e.prodCongr e) hq (discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure)
    (fun x : UnitSphere ↦ (x, -x)) hTR p
  have hs : range (fun x : UnitSphere ↦ (x, -x)) = {x : UnitSphere × UnitSphere | x.2 = -x.1} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  have hdim : (Module.finrank ℝ F₂ : ℤ) = 2 := by simp
  dsimp only at h
  rw [hs, hdim] at h
  simpa only [graphConstantAntidiagonalPlanes, e] using h

end JainFirst.NativeInterface.V2
