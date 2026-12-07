module

public import JainFirst.Pairwise.NativeOrdinaryCurvedConvention
public import JainFirst.Pairwise.NativeOrdinaryCorrectionFamilyAllStageCounts
public import JainFirst.Unconditional.OrdinaryStage.BaseStage

/-!
# The original graph endpoint from ordinary boundary compactifications

All stages use the same original ordinary family, local packet, analysis
weight, full chord carriers and complete native isolated-strip fibres.
The base chord carrier is nonempty by the protected product datum, and
the final Hamiltonian condition is a field of the ordinary family itself.
The base square follows from the required base-matrix vanishing.  Every
proper-stage square follows from the actual compactified index-two class
fibres and the same original conserved coefficients.

Thus the finite-count endpoint requires just three remaining geometric
inputs at these selected data: the zero base matrix, the proper-stage
boundary compactifications, and the adjacent-stage comparisons.  There is
no independently assumed differential-square field, finite-subcarrier
choice, base-nonemptiness premise, or final-Hamiltonian premise.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCurved

open Floer TwoBlockAcyclicity NativeBaseStage NativeRestoredStage
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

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

/-- All original differential squares are consequences of the required
base-zero input and the actual proper-stage compactifications. -/
theorem allStage_square_of_compactifications
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hbase : (counts ∅).matrixOver f = 0)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      BoundaryCompactification G φ P hw hs)
    (stage : Finset E) :
    ((counts stage).differentialOver f).comp ((counts stage).differentialOver f) = 0 := by
  by_cases hs : stage = ∅
  · subst stage
    have hd : (counts ∅).differentialOver f = 0 := by
      simp [StageCounts.differentialOver, hbase]
    simp [hd]
  · change ((retainedRegular_properStageCounts G φ P hw hRegular stage hs).differentialOver f).comp
      ((retainedRegular_properStageCounts G φ P hw hRegular stage hs).differentialOver f) = 0
    exact differential_square_eq_zero_of_compactification G φ P hw hRegular hs f
      hflow (hcompact stage hs)

/-- Construct the existing final finite-count witness on the actual
canonical all-stage carriers.  Only the three remaining geometric
conclusions are supplied; the other endpoint fields are derived. -/
def finiteCountWitness_of_compactifications
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hbase : (counts ∅).matrixOver f = 0)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f)) : FiniteCountWitness G f where
  stage := counts
  square := allStage_square_of_compactifications G φ P hw hRegular hPacket f
    hflow hbase hcompact
  baseNonempty := JainFirst.Unconditional.OrdinaryStage.baseNonempty G φ axes F aL P
  baseZero := hbase
  replaceEdge := by
    intro stage e he
    have hInsert : (insert e stage : Finset E) =
        @Insert.insert E (Finset E)
          (@Finset.instInsert E (fun a b : E ↦ Classical.propDecidable (a = b))) e stage := by
      ext x
      simp only [Finset.mem_insert]
    exact Eq.mp
      (congrArg (fun s : Finset E ↦ EdgeComparison ((counts s).differentialOver f)
        ((counts stage).differentialOver f)) hInsert)
      (hcompare stage e he)
  finalHamiltonian := P.final_zero

/-- The resulting witness retains the original datum at every stage,
including the protected base and the conditional zero-Hamiltonian final stage. -/
theorem finiteCountWitness_stage_datum
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hbase : (counts ∅).matrixOver f = 0)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f))
    (stage : Finset E) :
    ((finiteCountWitness_of_compactifications G φ P hw hRegular hPacket f
      hflow hbase hcompact hcompare).stage stage).datum = P.data stage := rfl

/-- The paper's graph intersection follows from the three remaining
geometric inputs, on exactly the same original selected family and units. -/
theorem intersection_of_compactifications
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hbase : (counts ∅).matrixOver f = 0)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f)) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty :=
  (finiteCountWitness_of_compactifications G φ P hw hRegular hPacket f
    hflow hbase hcompact hcompare).intersection

/-- The actual unit-vector flow conclusion, with exactly those remaining
ordinary and cylindrical geometric obligations kept explicit. -/
theorem unitFlow_of_compactifications
    (hflow : ∀ v, ∑ i : Fin 3, (f (φ v i).val.1 : K) = 0)
    (hbase : (counts ∅).matrixOver f = 0)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver f)
        ((counts stage).differentialOver f)) :
    ∃ x, G.IsUnitFlow x :=
  G.sphereIntersection_iff.mp
    (intersection_of_compactifications G φ P hw hRegular hPacket f
      hflow hbase hcompact hcompare)

/-- At the graph endpoint, use exactly the already constructed generic
circulation in its own characteristic-two field.  Conservation is proved,
so the only additional inputs here are the three remaining geometric ones. -/
theorem unitFlow_of_generic_compactifications (hb : G.Bridgeless)
    (hbase : (counts ∅).matrixOver (GenericCirculation.circulation G hb) = 0)
    (hcompact : ∀ (stage : Finset E) (hs : stage ≠ ∅),
      BoundaryCompactification G φ P hw hs)
    (hcompare : ∀ (stage : Finset E) (e : E), e ∉ stage →
      EdgeComparison ((counts (insert e stage)).differentialOver
          (GenericCirculation.circulation G hb))
        ((counts stage).differentialOver (GenericCirculation.circulation G hb))) :
    ∃ x, G.IsUnitFlow x :=
  unitFlow_of_compactifications G φ P hw hRegular hPacket
    (GenericCirculation.circulation G hb)
    (fun v ↦ GenericCirculation.circulation_vertex G hb v (φ v))
    hbase hcompact hcompare

end JainFirst.Pairwise.NativeOrdinaryCurved
