module

public import JainFirst.Unconditional.Polygon.Index.GraphClassWinding
public import JainFirst.Unconditional.Polygon.Index.DiscMaslovReduction
public import JainFirst.Unconditional.Polygon.Index.TorusMaslov
public import JainFirst.Unconditional.Polygon.Index.GraphMaslov

/-! Literal Maslov shifts on every decorated disc class. -/

public noncomputable section

open CategoryTheory TauCeti

namespace JainFirst.Unconditional.Polygon.Index

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (hc : G.Cubic)

theorem roundGraphWinding_disc_eq_decoratedMaslov (a : Option V2.Label)
    (B : DiscClass (V2.decoratedLabels G a)) :
    roundGraphWinding G φ (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) a B) = PaperFaithful.decoratedMaslov G hc a B :=
  (disc_eval_eq_of_torus G φ (roundGraphWinding G φ) (graphPolygonMaslov G hc)
    (fun j hj F => (roundGraphWinding_disc G φ j F).trans
      ((graphBraneDeterminantWinding_torus G φ hc j hj F).trans
        (graphPolygonMaslov_disc G hc j F).symm)) a B).trans
    (graphPolygonMaslov_disc G hc a B)

end JainFirst.Unconditional.Polygon.Index
