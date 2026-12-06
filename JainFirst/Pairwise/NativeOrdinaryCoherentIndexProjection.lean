module

public import JainFirst.Pairwise.NativeBaseStageProductDerivative
public import JainFirst.Floer.StripClassNaturality

/-!
# Project original base-strip class addition to every vertex

The fixed continuous map reads the original vertex block of the dart
sphere product and regroups its three coordinates into the native trine
product. It preserves both labelled boundary subsets. Naturality of the
actual integral polygon class therefore sends a class-addition identity
for the original base strips to the identical identity for their literal
`localBaseStrip` restrictions, with all original full chord paths retained.

No weight, datum, strip, chart, or transport is selected here.
-/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentIndex

open Floer Floer.V4 TrineAmbient TrineReindex NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS
open NativeBaseStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅

omit [DecidableEq V] in
/-- Literal base polygon-class addition projects to the same addition at
each original vertex factor, including stationary local factors. -/
theorem localBaseStrip_polygonClass_add
    {input middle output : BaseChord}
    (left : Strip (P.data ∅) middle output)
    (right : Strip (P.data ∅) input middle)
    (source : Strip (P.data ∅) input output)
    (hClass : source.polygonClass = left.polygonClass + right.polygonClass)
    (v : V) :
    (localBaseStrip G φ F aL P v source).polygonClass =
      (localBaseStrip G φ F aL P v left).polygonClass +
        (localBaseStrip G φ F aL P v right).polygonClass := by
  let f : C(Dart E → UnitSphere, TrineProduct) :=
    toTupleC.comp (blockRestrictC (vertexDartEquiv G φ) v)
  have hf : ∀ j, MapsTo f
      (stripLabels G.vertexConstraint (edgeStage (∅ : Finset E)) j)
      (stripLabels globalTrine globalEquators j) := by
    intro j p hp
    cases j with
    | false =>
        change toTuple (blockRestrict (vertexDartEquiv G φ) v p) ∈ globalTrine
        rw [globalTrine_eq_nativeLabels]
        exact (toTuple_mem_nativeLabels false _).2
          ((mem_vertexConstraint_iff G φ p).1 hp v)
    | true =>
        change toTuple (blockRestrict (vertexDartEquiv G φ) v p) ∈ globalEquators
        rw [globalEquators_eq_nativeLabels]
        exact (toTuple_mem_nativeLabels true _).2
          ((mem_base_torus G φ p).1 hp v)
  let projection := (PolygonClass.map
    (X := TopCat.of (Dart E → UnitSphere)) (Y := TopCat.of TrineProduct)
    (stripLabels G.vertexConstraint (edgeStage (∅ : Finset E)))
    (stripLabels globalTrine globalEquators) (TopCat.ofHom f) id hf).hom
  have hProjection {i o : BaseChord} (u : Strip (P.data ∅) i o) :
      projection u.polygonClass = (localBaseStrip G φ F aL P v u).polygonClass := by
    exact u.polygonClass_naturality (localBaseStrip G φ F aL P v u) f hf
      (fun q ↦ by
        rw [localBaseStrip_map G φ F aL P v u]
        rfl)
  calc
    (localBaseStrip G φ F aL P v source).polygonClass =
        projection source.polygonClass := (hProjection source).symm
    _ = projection left.polygonClass + projection right.polygonClass := by
      rw [hClass, map_add]
    _ = (localBaseStrip G φ F aL P v left).polygonClass +
        (localBaseStrip G φ F aL P v right).polygonClass := by
      rw [hProjection left, hProjection right]

end JainFirst.Pairwise.NativeOrdinaryCoherentIndex
