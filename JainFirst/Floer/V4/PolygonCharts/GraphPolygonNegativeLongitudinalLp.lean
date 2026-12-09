module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndNegativeLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflectionPolygonC1
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReclipField
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Native.SliceBlockGeometry

/-! Square-integrable ambient longitudinal derivative on the actual negative graph end. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (A : FloerGeometry (I := sphereProductModel (Dart E))
    (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  (hA : A.MatchesEnds)
  (hH : ∀ X Y : Option V2.Label,
    (A.pairData X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G A.pairData)
  {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set (Dart E → UnitSphere)}
  {ends : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)}
  (u : Polygon (A.polygonData n X d) labels ends)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "L" Y => V2.decoratedLabels G Y
local notation "j" Y => decoratedBraneParam G φ (V2.decoration Y)

include hA hH hRound

/-- A native graph polygon has square-integrable physical longitudinal derivative on each output
end of its actual selected height family. Roundness is read from the same
selected chord neighbourhood, and the boundary conditions are the original ones. -/
theorem memLp_roundGraphPolygon_negative_longitudinal
    (g : A.Generators (X 0) (X (Fin.last n))) (hg : ends 0 = g.val)
    (hLower : ∀ s ≤ (-1 : ℝ),
      u.toFun (((A.polygonData n X d).endChart 0).toFun (s, 0)) ∈ L (X 0))
    (hUpper : ∀ s ≤ (-1 : ℝ),
      u.toFun (((A.polygonData n X d).endChart 0).toFun (s, 1)) ∈ L (X (Fin.last n))) :
    MemLp (fun q : ℝ × ℝ ↦ fderiv ℝ (sphereProductInclusion (Dart E) ∘ u.toFun ∘
      ((A.polygonData n X d).endChart 0).toFun) q (1,0)) 2
      ((volume : Measure (ℝ × ℝ)).restrict (interior (endHalfStrip (decide ((0 : Fin (n+1)) = 0))))) := by
  let P := A.pairData (X 0) (X (Fin.last n))
  have hnd := (decorated_nativeNondegenerate_iff G φ P
    (V2.decoration (X 0)) (V2.decoration (X (Fin.last n)))).1
      (roundGraphRelativePair_nativeNondegenerate G φ A.pairData hH (X 0) (X (Fin.last n)))
  have h₀ : range (j (X 0)) = L (X 0) :=
    range_decoratedBraneParam G φ (V2.decoration (X 0))
  have h₁ : range (j (X (Fin.last n))) = L (X (Fin.last n)) :=
    range_decoratedBraneParam G φ (V2.decoration (X (Fin.last n)))
  have hc := memLp_polygonEnd_negative_longitudinal A hA hσ X d u 0
    rfl (Native.Slice.Block.productStructure_compatible (Dart E)) hnd
    (r := sphereProductInclusion (Dart E))
  rw [h₀, h₁] at hc
  apply hc g hg hLower hUpper ?_ (sphereProductInclusion_contMDiff (Dart E))
  obtain ⟨U, hU, hgraph, hJ⟩ := hRound (X 0) (X (Fin.last n)) g
  apply eventually_polygonEndFlow_round_cr_negative_closed A hA X d u 0 rfl
    (roundGraphHeightAxes G φ (X 0) (X (Fin.last n)))
    (roundGraphRelativePair_vectorField G φ A.pairData hH (X 0) (X (Fin.last n))) hU ?_ hJ
  intro t
  rw [hg]
  simpa only [chordParameter_coe] using hgraph t.val t.property

end JainFirst.Floer.V4
