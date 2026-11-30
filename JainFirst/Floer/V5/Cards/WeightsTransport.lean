module

public import JainFirst.Floer.V5.Cards.WeightsWinding
public import JainFirst.Floer.V5.Cards.PotentialTransport
public import JainFirst.TiltedTorusNaturality
public import JainFirst.Floer.V3.Cards.NormalizationPeriods
import all JainFirst.Floer.V5.Cards.WeightsWinding
import all JainFirst.Floer.V5.Cards.PotentialTransport
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V3.Cards.NormalizationPeriods
import all JainFirst.Floer.V3.Weights

/-!
# Transport of universal winding cocycles

Pull the original integral cocycles along the inverse map on the torus support.
Naturality of cycles, homology and the relative connecting map proves that the
character on the placed universal side has the original value on every moved disc.
This includes the hemisphere periods and the entire critical-lift equation.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti HomologicalComplex

namespace JainFirst.Floer.V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

variable {V E : Type} [Fintype E] (G : Graph V E) (g : TorusPlacement E)
  (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)

private def torusInverseChains :
    (Cₛ (TopCat.of (placedLabels G g .torus))) ⟶
      Cₛ (TopCat.of (cliffordTorus (Dart E))) :=
  𝔐 (TopPair.Hom.snd (torusPairInverse G g))

/-- Pull back the actual cocycle on all one-chains of the placed torus. -/
def transportWindingCocycle (i : Dart E) :
    (Cₛ (TopCat.of (placedLabels G g .torus))).X 1 ⟶ Zₘ :=
  (torusInverseChains G g).f 1 ≫ ω i

/-- The transported cocycles still annihilate boundaries. -/
theorem transportWindingCocycle_closed
    (hω : ∀ i, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).d 2 1 ≫ ω i = 0)
    (i : Dart E) :
    (Cₛ (TopCat.of (placedLabels G g .torus))).d 2 1 ≫
      transportWindingCocycle G g ω i = 0 := by
  unfold transportWindingCocycle
  rw [← Hom.comm_assoc, hω i, comp_zero]

private theorem transportWindingCocycle_period
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (positive : Bool)
    (hω : V3.WindingRepresentative e positive ω) (i : Dart E) :
    (Cₛ (TopCat.of (placedLabels G g .torus))).iCycles 1 ≫
      transportWindingCocycle G g ω i =
    (Cₛ (TopCat.of (placedLabels G g .torus))).homologyπ 1 ≫
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map
        (TopPair.Hom.snd (torusPairInverse G g)) ≫ V3.torusPeriod e positive i := by
  change _ ≫ (torusInverseChains G g).f 1 ≫ ω i = _
  rw [← cyclesMap_i_assoc, (hω i).2, ← homologyπ_naturality_assoc]
  rfl

/-- The placed side character agrees with the original winding on every moved disc. -/
private theorem transportBoundaryWinding_disc
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (positive : Bool)
    (hω : V3.WindingRepresentative e positive ω)
    (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
      (Dart E → ℤ)) (hν : V3.UniversalBoundaryWinding G ν ω)
    (B : DiscClass (cliffordTorus (Dart E))) (i : Dart E) :
    normalizationBoundaryWinding G g (transportWindingCocycle G g ω)
      (transportWindingCocycle_closed G g ω (fun i ↦ (hω i).1))
      ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (decoratedLabels G g) none).hom
          (TopPair.singularHomologyMap (torusPairMap G g) Zₘ 2 B)) i =
      ν ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (V2.decoratedLabels G) none).hom B) i := by
  let ω' := transportWindingCocycle G g ω
  have hω' := transportWindingCocycle_closed G g ω (fun i ↦ (hω i).1)
  rw [universalBoundaryWinding_disc G g _ ω'
    (UniversalBoundaryWinding_holds G g ω' hω') i _
    (transportWindingCocycle_period G g ω e positive hω i)]
  rw [V3.universalBoundaryWinding_disc G e positive ν ω hω hν B i]
  have hd := ConcreteCategory.congr_hom
    (TopPair.singularHomologyδ_naturality Zₘ (torusPairInverse G g) 2 1 (by simp))
    (TopPair.singularHomologyMap (torusPairMap G g) Zₘ 2 B)
  change _ = (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
    (cliffordTorus (Dart E))).singularHomologyδ Zₘ 2 1 (by simp)
      (TopPair.singularHomologyMap (torusPairInverse G g) Zₘ 2
        (TopPair.singularHomologyMap (torusPairMap G g) Zₘ 2 B)) at hd
  rw [torusPairInverse_map] at hd
  exact congrArg (V3.torusPeriod e positive i) hd

end JainFirst.Floer.V5
