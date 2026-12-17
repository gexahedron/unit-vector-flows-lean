module

public import JainFirst.Floer.AffinePreparedPairStructures
public import JainFirst.Floer.AffineCenteredPairNeck
public import JainFirst.Floer.AffineCenteredCutFamily
public import JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.NativeInterface.V2.AffineTreeMarks
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.EdgeContraction

/-! Exact compatible-structure plateaus on actual selected polygon data. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

namespace MarkedAffineSplice.AffineEndRadii

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- The selected structure has the prescribed input paths inside all its caps and
the prescribed output path beyond its enclosing radius. -/
structure StructurePlateaus (D : PolygonData d form) (P : Fin (n + 1) → StripData form) : Prop where
  input (i : Fin n) {z : ℂ} (hz : z ∈ d.surface)
      (hCap : ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ R.input i) :
    D.complexStructure z = (P i.succ).complexStructure.freezeSmooth (affineNeckTime d i z)
  output {z : ℂ} (hz : z ∈ d.surface)
      (hExt : R.output ≤ ‖outputHalfPlaneCoordinate d z - (affineOutputAnchor d hn : ℂ)‖) :
    D.complexStructure z = (P 0).complexStructure.freezeSmooth (affineNeckTime d ⟨0,hn⟩ z)

/-- The explicit prepared structure is one actual source of both complete plateaus. -/
theorem polygonDataWithPairStructures_structurePlateaus [FiniteDimensional ℝ E]
    {J₀ : SmoothAlmostComplexStructure I M} (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀) :
    R.StructurePlateaus (R.polygonDataWithPairStructures P h₀) P where
  input i := by
    intro z _ hCap
    exact R.preparedStructure_input P h₀ i hCap
  output := by
    intro z _ hExt
    exact R.preparedStructure_exterior P h₀ (fun j ↦ (R.outputExterior_away_inputCaps j hExt).le)

end MarkedAffineSplice.AffineEndRadii

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}
  (R : T.AffineTreeEndRadii hT) (P : O × O → StripData form)
  (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form)
  (hD : ∀ v, (R v).StructurePlateaus (D v) (P ∘ T.punctureLabels v))
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "V" => T.affineCenteredImageRegion hT R p hp

include hD

private theorem centeredAdjacent_structure_eq_of_plateaus (e : Fin T.edges) {y : ℂ}
    (hRoot : y ∈ V (T.parent e)) (hChild : y ∈ V e.succ) :
    (D (T.parent e)).complexStructure (((A).gauge (T.parent e)).invFun y) =
      (D e.succ).complexStructure (((A).gauge e.succ).invFun y) := by
  let F := (A).gauge e.succ
  let G := (A).gauge (T.parent e)
  have h₁ : y ∈ ((A).contraction.tree.domain ((A).contraction.vertex e.succ)).surface := by
    rw [T.fibreSurface_eq_positiveSurface hT p hp e.succ]
    exact hChild.1
  have h₂ : y ∈ ((A).contraction.tree.domain ((A).contraction.vertex (T.parent e))).surface := by
    rw [T.fibreSurface_eq_positiveSurface hT p hp (T.parent e)]
    exact hChild.1
  have hF := T.affineContract_inverse_maps_surface hT p hn e.succ h₁
  have hG := T.affineContract_inverse_maps_surface hT p hn (T.parent e) h₂
  have hO := hChild.2.1
  rw [incomingCollar_succ] at hO
  have hCap : ‖outputHalfPlaneCoordinate (T.domain (T.parent e)) (G.invFun y) -
      (finiteCoordinate (T.domain (T.parent e)) (T.slot e) : ℂ)‖ ≤ (R (T.parent e)).input (T.slot e) := hO.2.le
  have hI : T.edgeDilation hT p.1 e * (R e.succ).output < T.affineCenteredNodeDistance hT p hn e y :=
    lt_of_not_ge (fun h ↦ hRoot.2.2 e rfl ⟨hRoot.1,h⟩)
  have hDist := T.affineContract_neckCoordinate_on_fibre hT p hn e (hp e) y h₁
  change T.affineCenteredNodeDistance hT p hn e y = _ at hDist
  rw [hDist] at hI
  have hExt : (R e.succ).output ≤ ‖outputHalfPlaneCoordinate (T.domain e.succ) (F.invFun y) -
      (affineOutputAnchor (T.domain e.succ) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 e.succ)) : ℂ)‖ :=
    (lt_of_mul_lt_mul_left hI (edgeDilation_pos T hT p.1 hn e (hp e)).le).le
  have hPair : (P ∘ T.punctureLabels (T.parent e)) (T.slot e).succ = (P ∘ T.punctureLabels e.succ) 0 :=
    congrArg P (nodalInput_labels hT e)
  rw [(hD (T.parent e)).input (T.slot e) hG hCap, (hD e.succ).output hF hExt, hPair]
  congr 1
  exact T.affineContract_neckTime_on_fibre hT p hn e (hp e) y h₁

/-- The exact overlap equation is independent of the choices of the fields away
from their prescribed full plateaus. -/
theorem affineCenteredImageRegion_structure_eq_of_plateaus
    (hB : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (v w : Fin (T.edges + 1)) {y : ℂ} (hv : y ∈ V v) (hw : y ∈ V w) :
    (D v).complexStructure (((A).gauge v).invFun y) = (D w).complexStructure (((A).gauge w).invFun y) := by
  by_cases hwv : v = w
  · subst w
    rfl
  obtain ⟨e,he,he'⟩ | ⟨e,he,he'⟩ := T.affineCenteredImageRegion_overlap_adjacent hT R p hp hB hwv hv hw
  · subst v
    subst w
    exact T.centeredAdjacent_structure_eq_of_plateaus hT R P D hD p hp e hv hw
  · subst v
    subst w
    exact (T.centeredAdjacent_structure_eq_of_plateaus hT R P D hD p hp e hw hv).symm

end DomainTree
end JainFirst.NativeInterface.V2

