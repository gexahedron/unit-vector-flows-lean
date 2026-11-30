module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndPositiveLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowRound
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReclipField
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.Cards.ClassInvariant2Chains
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Native.SliceBlockGeometry

/-! Square-integrable ambient longitudinal derivative on the actual positive graph end. -/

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

/-- A native graph polygon has square-integrable physical longitudinal derivative on each input
end of its actual selected height family. Roundness is read from the same
selected chord neighbourhood, and the boundary conditions are the original ones. -/
theorem memLp_roundGraphPolygon_positive_longitudinal (k : Fin n)
    (g : A.Generators (X k.castSucc) (X k.succ)) (hg : ends k.succ = g.val)
    (hLower : ∀ s ≥ (1 : ℝ),
      u.toFun (((A.polygonData n X d).endChart k.succ).toFun (s, 0)) ∈ L (X k.castSucc))
    (hUpper : ∀ s ≥ (1 : ℝ),
      u.toFun (((A.polygonData n X d).endChart k.succ).toFun (s, 1)) ∈ L (X k.succ)) :
    MemLp (fun q : ℝ × ℝ ↦ fderiv ℝ (sphereProductInclusion (Dart E) ∘ u.toFun ∘
      ((A.polygonData n X d).endChart k.succ).toFun) q (1,0)) 2
      ((volume : Measure (ℝ × ℝ)).restrict (interior (endHalfStrip (decide (k.succ = 0))))) := by
  let P := A.pairData (X k.castSucc) (X k.succ)
  have hnd := (decorated_nativeNondegenerate_iff G φ P
    (V2.decoration (X k.castSucc)) (V2.decoration (X k.succ))).1
      (roundGraphRelativePair_nativeNondegenerate G φ A.pairData hH (X k.castSucc) (X k.succ))
  have h₀ : range (j (X k.castSucc)) = L (X k.castSucc) :=
    range_decoratedBraneParam G φ (V2.decoration (X k.castSucc))
  have h₁ : range (j (X k.succ)) = L (X k.succ) :=
    range_decoratedBraneParam G φ (V2.decoration (X k.succ))
  have hc := memLp_polygonEnd_positive_longitudinal A hA hσ X d u k.succ
    (Fin.succ_ne_zero k) (Native.Slice.Block.productStructure_compatible (Dart E)) hnd
    (r := sphereProductInclusion (Dart E))
  rw [h₀, h₁] at hc
  apply hc g hg hLower hUpper ?_ (sphereProductInclusion_contMDiff (Dart E))
  obtain ⟨U, hU, hgraph, hJ⟩ := hRound (X k.castSucc) (X k.succ) g
  apply eventually_polygonEndFlow_round_cr_closed A hA X d u k.succ (Fin.succ_ne_zero k)
    (roundGraphHeightAxes G φ (X k.castSucc) (X k.succ))
    (roundGraphRelativePair_vectorField G φ A.pairData hH (X k.castSucc) (X k.succ)) hU ?_ hJ
  intro t
  rw [hg]
  simpa only [chordParameter_coe] using hgraph t.val t.property

end JainFirst.Floer.V4
