module

public import JainFirst.Floer.GraphActiveDiscRegularity
public import JainFirst.Floer.GraphDiscPiRegularSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphDiscPiRegularSection
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Native.SliceBlockGeometry

/-!
# Full regularity of every original Clifford hemisphere branch

Exactly one spherical factor moves.  Its full Cartesian derivative has
index three; all other original equator factors have index one.  The
literal finite product on the original raw-jet source therefore has
index equal to the number of sphere factors plus two, and is onto.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "F" => EuclideanSpace ℝ (Fin 2)

/-- Every chosen active coordinate, either hemisphere and every original
boundary phase have their true full native Fredholm section of index n+2. -/
theorem exists_graphCliffordDiscRegularSection (hq : 2 < q)
    (j : ι) (k : Bool) (a : ι → Circle) :
    Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) (graphCliffordDiscPlanes j)
      (potentialProductStructure ι) (graphCliffordDiscMap hq j k a 0)
      (Set.pi Set.univ (fun _ : ι ↦ roundDiscSphereEquator))
      ((Fintype.card ι : ℤ) + 2)) := by
  let : Nonempty ι := ⟨j⟩
  let P : ι → ℂ → Submodule ℝ F := fun i ↦ graphCliffordFactorPlanes (decide (i = j))
  let n : ι → ℤ := fun i ↦ if decide (i = j) then 3 else 1
  have h := exists_graphDiscPiRegularSection P (fun _ ↦ TiltedTorus.sphereStructure)
    (potentialProductStructure ι) Native.Slice.Block.productStructure_apply
    (fun i ↦ graphCliffordFactorMap hq k (a i) (decide (i = j)) 0)
    (fun _ ↦ roundDiscSphereEquator) n
    (fun i ↦ graphCliffordFactorRegularSection hq k (a i) (decide (i = j)))
  have hc : (fun z i ↦ graphCliffordFactorMap hq k (a i) (decide (i = j)) 0 z) =
      graphCliffordDiscMap hq j k a 0 := by
    funext z i
    change _ = graphCliffordFactorMap hq k (a i) (decide (i = j))
      (graphDiscPiDomainEquiv P 0 i) z
    rw [(graphDiscPiDomainEquiv P).map_zero]
    rfl
  have hn : (∑ i, n i) = (Fintype.card ι : ℤ) + 2 := by
    calc
      (∑ i, n i) = ∑ i : ι, ((1 : ℤ) + if i = j then 2 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = j <;> simp [n, hi]
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [hc, hn] at h
  exact h

end JainFirst.NativeInterface.V2
