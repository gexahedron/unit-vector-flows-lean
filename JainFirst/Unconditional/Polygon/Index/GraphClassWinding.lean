module

public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
public import JainFirst.Floer.PolygonWinding
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.RelativeLineWinding

/-! The common signed-class evaluation determined by the actual brane sections. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex TauCeti
open MonoidalCategory

namespace JainFirst.Unconditional.Polygon.Index

open Floer

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local instance : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "T" => roundDeterminantPair (E := E)
local notation "WChain" => TopPair.singularChainComplex (T) Zₘ
local notation "L" => V2.decoratedLabels G
local notation "AmbientTop" => TopCat.of (Dart E → UnitSphere)

/-- Choose a single representative of the winding Thom class for all polygons,
strip squares and chord prisms. -/
def roundWindingCocycle : ((WChain).linearYonedaObj ℤ Zₘ).cycles 2 :=
  (((WChain).linearYonedaObj ℤ Zₘ).moduleCat_homologyπ_surjective 2
    (roundDeterminantThomClass (E := E))).choose

theorem roundWindingCocycle_class :
    ((WChain).linearYonedaObj ℤ Zₘ).homologyπ 2 (roundWindingCocycle (E := E)) =
      roundDeterminantThomClass (E := E) :=
  (((WChain).linearYonedaObj ℤ Zₘ).moduleCat_homologyπ_surjective 2
    (roundDeterminantThomClass (E := E))).choose_spec

/-- The common integral winding on the actual signed classes. -/
def roundGraphWindingLinear : PolygonClass AmbientTop L →ₗ[ℤ] ℤ :=
  polygonWindingOnClasses (X := AmbientTop) (P := T) L (roundDeterminantZero (E := E))
    (fun a ↦ TopPair.Hom.snd (graphBraneDeterminantPairMap G φ a))
    (graphBraneDeterminantBoundaryHomotopy G φ) (roundWindingCocycle (E := E))

def roundGraphWinding : PolygonClass AmbientTop L →+ ℤ :=
  (roundGraphWindingLinear G φ).toAddMonoidHom

theorem roundDeterminantBoundaryHomotopy_h (a : Option V2.Label) :
    (TopCat.ofHom (ContinuousMap.subtypeVal (L a)) ▷ TopCat.I) ≫
        (graphBraneDeterminantHomotopy G φ a).h =
      (graphBraneDeterminantBoundaryHomotopy G φ a).h := by
  apply TopCat.ext
  intro x
  exact (graphBraneDeterminantBoundaryHomotopy_apply G φ a (TopCat.I.homeomorph x.2) x.1).symm

/-- On a class with a single boundary label the winding is exactly the relative
Thom pairing of that graph brane's squared determinant section. -/
theorem roundGraphWinding_disc (a : Option V2.Label) (B : DiscClass (L a)) :
    roundGraphWinding G φ (PolygonClass.disc (X := AmbientTop) L a B) =
      complexLineSectionWinding (graphBraneDeterminantPairMap G φ a) B := by
  change roundGraphWindingLinear G φ (PolygonClass.disc (X := AmbientTop) L a B) = _
  have h := polygonWindingOnClasses_disc (P := T) (X := AmbientTop)
    L (roundDeterminantZero (E := E))
    (fun j ↦ TopPair.Hom.snd (graphBraneDeterminantPairMap G φ j))
    (graphBraneDeterminantBoundaryHomotopy G φ) (roundWindingCocycle (E := E))
    a (graphBraneDeterminantPairMap G φ a) (graphBraneDeterminantHomotopy G φ a)
    (roundDeterminantBoundaryHomotopy_h G φ a) B
  rw [complexLineSectionWinding, ModuleCat.comp_apply, complexLineThomWinding]
  exact h.trans (congrArg (fun c : ((WChain).linearYonedaObj ℤ Zₘ).homology 2 ↦
    (T).singularKronecker ℤ 2 c
      (TopPair.singularHomologyMap (graphBraneDeterminantPairMap G φ a) Zₘ 2 B))
    (roundWindingCocycle_class (E := E)))

end JainFirst.Unconditional.Polygon.Index
