module

public import JainFirst.Floer.AffineCenteredCutFamily
public import JainFirst.Floer.AffineCenteredPairNeck
public import JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.Floer.AffineCenteredCutFamily
import all JainFirst.Floer.AffineCenteredTreeRegions
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds

/-! Structure matching on every actual centered cut intersection. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (P : O × O → StripData form) (h₀ : form.Compatible J₀)
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hN" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hN
local notation "V" => T.affineCenteredImageRegion hT R p hp
local notation "Q" => (fun v ↦ P ∘ T.punctureLabels v)
local notation "D" => (fun v ↦ AffineEndRadii.polygonDataWithPairStructures (R v) (Q v) h₀)

private theorem centeredAdjacent_structure_eq (e : Fin T.edges) {y : ℂ}
    (hRoot : y ∈ V (T.parent e)) (hChild : y ∈ V e.succ) :
    (D (T.parent e)).complexStructure (((A).gauge (T.parent e)).invFun y) =
      (D e.succ).complexStructure (((A).gauge e.succ).invFun y) := by
  have hy : y ∈ ((A).contraction.tree.domain ((A).contraction.vertex e.succ)).surface := by
    rw [T.fibreSurface_eq_positiveSurface hT p hp e.succ]
    exact hChild.1
  have hO := hChild.2.1
  rw [incomingCollar_succ] at hO
  have hI : T.edgeDilation hT p.1 e * (R e.succ).output < T.affineCenteredNodeDistance hT p hN e y :=
    lt_of_not_ge (fun h ↦ hRoot.2.2 e rfl ⟨hRoot.1,h⟩)
  have hPair : (Q (T.parent e)) (T.slot e).succ = (Q e.succ) 0 := congrArg P (nodalInput_labels hT e)
  exact T.affineCenteredOverlap_structure hT R Q h₀ p hN e (hp e) hPair y hy hI hO.2

/-- On the whole true overlap of any two cuts, the original compatible structures
agree in the parent coordinates. The nodal pair equality comes from tree validity. -/
theorem affineCenteredImageRegion_structure_eq
    (hBound : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)
    (v w : Fin (T.edges + 1)) {y : ℂ} (hv : y ∈ V v) (hw : y ∈ V w) :
    (D v).complexStructure (((A).gauge v).invFun y) = (D w).complexStructure (((A).gauge w).invFun y) := by
  by_cases h : v = w
  · subst w
    rfl
  obtain ⟨e,he,he'⟩ | ⟨e,he,he'⟩ := T.affineCenteredImageRegion_overlap_adjacent hT R p hp hBound h hv hw
  · subst v
    subst w
    exact T.centeredAdjacent_structure_eq hT R P h₀ p hp e hv hw
  · subst v
    subst w
    exact (T.centeredAdjacent_structure_eq hT R P h₀ p hp e hw hv).symm

end JainFirst.NativeInterface.V2.DomainTree

