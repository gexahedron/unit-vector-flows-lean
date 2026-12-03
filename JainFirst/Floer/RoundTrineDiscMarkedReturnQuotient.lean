module

public import JainFirst.Floer.RoundTrineDiscMarkedPhysicalReturnChart
import all JainFirst.Floer.RoundTrineDiscMarkedPhysicalReturnChart
import all JainFirst.Floer.Disc
import all JainFirst.NativeInterface.V2.DiscEndpoints

/-! The exact original marked quotient on the local actual weak solution slice. -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.NativeInterface.V2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 1750000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1
local notation "R" => TrineSplitPlane

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private local instance roundTrineMarkedModuliTopology (i : Fin 3) :
    TopologicalSpace (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :=
  discModuliTopology (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)

/-- The actual smooth graph's marked zero set maps onto an open germ
of the original marked conformal quotient, with literal continuous
inverse and its entire normalized representative. -/
theorem exists_roundTrineDiscMarkedReturnQuotientChart (hq : 2 < q) (i : Fin 3) (g : TriangleRotationGroup)
    (e : RoundTrineDiscBoundaryChart hq i)
    (he₀ : 0 ∈ e.source) (he : e 0 = triangleBoundaryDisc hq i)
    (hFlat : ∀ x ∈ e.source, roundTrineDiscFlattenedGraph hq i (e x).val = x.val) :
    ∃ (hzero : triangleDiscNonlinearDbar hq i e 0 = 0)
      (Q : @OpenPartialHomeomorph (RoundTrineDiscMarkedWeakZero hq i e)
        (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))
        inferInstance (discModuliTopology (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))),
      let z₀ : RoundTrineDiscMarkedWeakZero hq i e := ⟨0, hzero⟩
      z₀ ∈ Q.source ∧ Q z₀ = Quotient.mk _ (triangleRotatedReference i g) ∧
      ∀ ξ : RoundTrineDiscMarkedWeakZero hq i e, ξ ∈ Q.source → ξ.val.val ∈ e.source ∧
        ∃ u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i),
          (u.mark 0 : ℂ) = 1 ∧ Q ξ = Quotient.mk _ u ∧
          MapsTo u.map.val closedDisc (trineRotatedAffineChart i g).source ∧
          ∀ z : K, representativeL hq (e ξ.val.val).val z =
            trineRotatedAffineChart i g (u.map.val z) := by
  have hChart := @exists_roundTrineDiscMarkedPhysicalReturnChart q ‹Fact (1 ≤ (q : ℝ≥0∞))›
    hq i g e he₀ he hFlat
  obtain ⟨hzero, J, hJmem, hJ₀, hJ⟩ := hChart
  let Z := RoundTrineDiscMarkedWeakZero hq i e
  let M := DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)
  let H : M ≃ₜ triangle := triangleClassEvaluationHomeomorph i
  let Q : OpenPartialHomeomorph Z M := J.trans H.symm.toOpenPartialHomeomorph
  let z₀ : Z := ⟨0, hzero⟩
  have hQ₀ : z₀ ∈ Q.source := ⟨hJmem, trivial⟩
  have hQref : Q z₀ = Quotient.mk _ (triangleRotatedReference i g) := by
    change H.symm (J z₀) = _
    rw [hJ₀, triangleClassEvaluationHomeomorph_symm_apply, triangleClassMarkedSection_roundTrineReference]
  refine ⟨hzero, Q, hQ₀, hQref, ?_⟩
  intro x hx
  obtain ⟨heS, hMap, hRead⟩ := hJ x hx.1
  refine ⟨heS, triangleClassMarkedSection i (J x), triangleClassMarkedSection_mark i (J x), ?_, hMap, hRead⟩
  exact triangleClassEvaluationHomeomorph_symm_apply i (J x)

end JainFirst.PaperFaithful.Pearl2
