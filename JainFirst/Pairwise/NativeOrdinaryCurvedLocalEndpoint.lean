module

public import JainFirst.Pairwise.NativeOrdinaryCurvedLocalBoundary
public import JainFirst.Pairwise.NativeOrdinaryCurvedEndpoint
public import JainFirst.Pairwise.GraphNativeFiniteCount
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyAllStageCounts
import all JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.NativeVertexSwapDegrees

/-!
# Replace the base-zero premise by four local classwise compactification families

The original product transfer sends vanishing of every complete local
native fibre to vanishing of the same ordinary family's base matrix.
The local square is now a consequence of four actual diagonal classwise
compactification families, each over all original integral classes, while
the established semilinear symmetry gives the local zero counts. Arbitrary
coefficient fields must supply their vertex automorphisms explicitly. Only
for the existing generic circulation are those automorphisms derived here.

The selected F, local parameter, decay weight, original whole packet,
ordinary family P, and all canonical stage counts are unchanged. The
remaining geometric inputs are the four local classwise compactification
families, the proper-stage compactifications, and the adjacent-stage comparisons.
There is no new choice of analytic data, omitted weight cap, assumed
count equation, or geometric compactification existence theorem.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCurvedLocal

open Floer TwoBlockAcyclicity NativeBaseStage NativeRestoredStage
open NativeTorusWeights NativeTrineWeights
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ : ℝ}
  {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)
  (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
  (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
  {K : Type} [Field K] [CharP K 2] (f : E → Kˣ)

local notation "counts" => originalPacket_retainedRegular_stageCounts G φ P hw hRegular hPacket

/-- The exact vertex automorphisms needed by the established local cancellation,
acting on the prescribed inverse-circulation units in the same field. -/
def VertexCoefficientSymmetries : Prop :=
  ∀ v : V, ∃ σ : K ≃+* K, ∀ i : Fin 3,
    Units.map σ.toMonoidHom ((f (φ v i).val.1)⁻¹) =
      (f (φ v (trineSwapIndex i)).val.1)⁻¹

/-- The canonical empty-stage count is the original product count on the
same datum, complete fibres, and unchanged native graph exponent. -/
theorem baseCounts_eq_nativeBaseCounts :
    counts ∅ = GraphCoefficients.nativeBaseCounts G φ (fun _ : V ↦ F.data aL) (P.data ∅)
      (baseHamiltonian G φ axes F aL P) (baseComplexStructure G φ axes F aL P)
      (fun _ ↦ chordFintype F aL hε hπ)
      (fun _ ↦ rigidFintype F aL hPacket) := rfl

/-- Four local classwise compactification families and the explicit field
symmetries imply zero for the original all-stage constructor's actual base matrix. -/
theorem baseMatrix_eq_zero_of_compactification
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hsym : VertexCoefficientSymmetries G φ f)
    (hlocal : DiagonalCompactification F aL δ) :
    (counts ∅).matrixOver f = 0 := by
  rw [baseCounts_eq_nativeBaseCounts G φ P hw hRegular hPacket]
  apply GraphCoefficients.nativeBaseCounts_matrixOver_zero G φ
    (fun _ : V ↦ F.data aL) (P.data ∅)
    (baseHamiltonian G φ axes F aL P) (baseComplexStructure G φ axes F aL P)
    (chords := fun _ ↦ chordFintype F aL hε hπ)
    (rigid := fun _ ↦ rigidFintype F aL hPacket) f
  intro v input output
  obtain ⟨σ, hσ⟩ := hsym v
  exact count_eq_zero_of_compactification F aL hPacket
    (fun i ↦ (f (φ v i).val.1)⁻¹)
    (by simpa only [Units.val_inv_eq_inv_val, inv_inv] using hflow v)
    σ hσ hlocal input output

/-- The existing generic circulation provides the required automorphisms
of its own field, also on the original reciprocal coefficient units. -/
theorem generic_vertexCoefficientSymmetries (hb : G.Bridgeless) :
    VertexCoefficientSymmetries G φ (GenericCirculation.circulation G hb) := by
  intro v
  obtain ⟨σ, _hi, h₀, h₁, h₂⟩ := GenericCirculation.exists_vertex_involution G hb v (φ v)
  refine ⟨σ, fun i ↦ ?_⟩
  apply Units.ext
  change σ ((GenericCirculation.circulation G hb (φ v i).val.1 :
      GenericCirculation.Coeff E)⁻¹) =
    (GenericCirculation.circulation G hb (φ v (trineSwapIndex i)).val.1 :
      GenericCirculation.Coeff E)⁻¹
  rw [map_inv₀]
  fin_cases i
  · simpa [trineSwapIndex] using congrArg (fun z : GenericCirculation.Coeff E ↦ z⁻¹) h₀
  · simpa [trineSwapIndex] using congrArg (fun z : GenericCirculation.Coeff E ↦ z⁻¹) h₁
  · simpa [trineSwapIndex] using congrArg (fun z : GenericCirculation.Coeff E ↦ z⁻¹) h₂

/-- In the already constructed generic field, the original base matrix
needs only the four same-datum local classwise compactification families. -/
theorem generic_baseMatrix_eq_zero_of_compactification (hb : G.Bridgeless)
    (hlocal : DiagonalCompactification F aL δ) :
    (counts ∅).matrixOver (GenericCirculation.circulation G hb) = 0 :=
  baseMatrix_eq_zero_of_compactification G φ P hw hRegular hPacket
    (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v))
    (generic_vertexCoefficientSymmetries G φ hb) hlocal

/-- The complete finite-count witness on exactly the original stage family,
now taking geometric local compactifications instead of a base count equation. -/
def finiteCountWitness_of_local_compactifications
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hsym : VertexCoefficientSymmetries G φ f)
    (hlocal : DiagonalCompactification F aL δ)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      NativeOrdinaryCurved.BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f)) : FiniteCountWitness G f :=
  NativeOrdinaryCurved.finiteCountWitness_of_compactifications G φ P hw hRegular hPacket f
    hflow (baseMatrix_eq_zero_of_compactification G φ P hw hRegular hPacket f hflow hsym hlocal)
    hcompact hcompare

/-- The local replacement of the base premise preserves every literal stage datum. -/
theorem finiteCountWitness_stage_datum
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hsym : VertexCoefficientSymmetries G φ f)
    (hlocal : DiagonalCompactification F aL δ)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      NativeOrdinaryCurved.BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f)) (stage : Finset E) :
    ((finiteCountWitness_of_local_compactifications G φ P hw hRegular hPacket f
      hflow hsym hlocal hcompact hcompare).stage stage).datum = P.data stage := rfl

/-- The actual graph intersection follows on the same local datum and stage family. -/
theorem intersection_of_local_compactifications
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hsym : VertexCoefficientSymmetries G φ f)
    (hlocal : DiagonalCompactification F aL δ)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      NativeOrdinaryCurved.BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f)) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty :=
  (finiteCountWitness_of_local_compactifications G φ P hw hRegular hPacket f
    hflow hsym hlocal hcompact hcompare).intersection

/-- The original unit-vector-flow endpoint with its geometric obligations
explicit and its arbitrary-field automorphism hypotheses retained. -/
theorem unitFlow_of_local_compactifications
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hsym : VertexCoefficientSymmetries G φ f)
    (hlocal : DiagonalCompactification F aL δ)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      NativeOrdinaryCurved.BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f)) :
    ∃ x, G.IsUnitFlow x :=
  G.sphereIntersection_iff.mp
    (intersection_of_local_compactifications G φ P hw hRegular hPacket f
      hflow hsym hlocal hcompact hcompare)

/-- The generic witness derives conservation, all field symmetries and the
base-zero field, retaining only the three stated geometric obligations. -/
def finiteCountWitness_of_generic_local_compactifications (hb : G.Bridgeless)
    (hlocal : DiagonalCompactification F aL δ)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      NativeOrdinaryCurved.BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver
          (GenericCirculation.circulation G hb))
        ((counts stage).differentialOver (GenericCirculation.circulation G hb))) :
    FiniteCountWitness G (GenericCirculation.circulation G hb) :=
  finiteCountWitness_of_local_compactifications G φ P hw hRegular hPacket
    (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v))
    (generic_vertexCoefficientSymmetries G φ hb) hlocal hcompact hcompare

/-- At the generic graph endpoint there is no separate base matrix or
square assumption: only local/proper compactifications and edge comparisons remain. -/
theorem unitFlow_of_generic_local_compactifications (hb : G.Bridgeless)
    (hlocal : DiagonalCompactification F aL δ)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      NativeOrdinaryCurved.BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver
          (GenericCirculation.circulation G hb))
        ((counts stage).differentialOver (GenericCirculation.circulation G hb))) :
    ∃ x, G.IsUnitFlow x :=
  G.sphereIntersection_iff.mp
    (finiteCountWitness_of_generic_local_compactifications G φ P hw hRegular hPacket
      hb hlocal hcompact hcompare).intersection

end JainFirst.Pairwise.NativeOrdinaryCurvedLocal
