module

public import JainFirst.PaperFaithful.Pearl.GraphSelfChordCaps
public import JainFirst.PaperFaithful.Coefficients
public import JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap
public import JainFirst.PaperFaithful.Pearl.SelfBraneRelativeHurewicz
public import JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.PaperFaithful.Pearl.GraphSelfChordCaps

/-! Reference capping for the literal source pullback and its prescribed
ambient and brane character, on the same self-strip configurations. -/

public noncomputable section

open CategoryTheory Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  (a : V2.Label)

local notation "S" => (V2.decoratedLabels G ∘ (some : V2.Label → Option V2.Label))
local notation "DS" => (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
local notation "Ambient" => TopCat.of (Dart E → UnitSphere)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

include φ in
/-- Fixed actual reference cap on the same generator that defines the
self complex in the final source category. -/
def graphSourceSelfChordReferenceCap (g : (DS).Generators a a) :
    SelfChordReferenceCap (S a) g.val g.property.1 g.property.2.1 := by
  letI : SimplyConnectedSpace (Dart E → UnitSphere) := V4.sphereDartProduct_simplyConnected
  letI : PathConnectedSpace (S a) := by
    rw [congrFun (V4.decoratedLabels_some G) a]
    exact isPathConnected_iff_pathConnectedSpace.1 (V4.isPathConnected_graphLabels G φ a)
  exact nativeSelfChordReferenceCap DS a g

variable (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

local notation "w" => (V4.pinnedSourceWeight G q βV βE (criticalLift G q))

@[expose] def transportDiscClass {M : Type} [TopologicalSpace M] {A B : Set M}
    (h : A = B) (u : DiscClass A) : DiscClass B :=
  h ▸ u

private theorem cast_disc_class {M O : Type} [TopologicalSpace M] {A B : O → Set M}
    (a : O) (h : A = B) (u : DiscClass (A a)) :
    cast (congrArg (fun L ↦ ↥(PolygonClass (TopCat.of M) L)) h)
        (PolygonClass.disc (X := TopCat.of M) A a u) =
      PolygonClass.disc (X := TopCat.of M) B a (transportDiscClass (congrFun h a) u) := by
  subst B
  rfl

omit [Fintype V] in
/-- The prescribed graph-source character restricts on a capped disc
to its original relative brane lift, including all integral class data. -/
theorem graphSourceSelfDisc_character (B : DiscClass (S a)) :
    w (PolygonClass.disc (X := Ambient) S a B) =
      (V2.sourceLifts G q βV βE (criticalLift G q) a).evaluate
        (transportDiscClass (congrFun (V4.decoratedLabels_some G) a) B) := by
  rw [V4.pinnedSourceWeight_apply,cast_disc_class a (V4.decoratedLabels_some G) B, PolygonClass.evaluate_disc]

/-- The original fixed self-strip carries the ordinary projected
capped relative class using the same chosen reference cap at each chord. -/
def graphSourceSelfStripCappedRelativeClass {input output : (DS).Generators a a}
    (u : JainFirst.NativeInterface.Strip input output) :
    ↥((TopPair.ofSubset (X := Ambient) (S a)).singularHomology Zₘ 2) :=
  selfBraneSquareCappedRelativeClass S a u.map u.atLower u.atUpper
    (graphSourceSelfChordReferenceCap G φ D a output)
    (graphSourceSelfChordReferenceCap G φ D a input) u.atOutput u.atInput

/-- The canonical relative label gives the literal open graph-source
weight after the two fixed generator factors. -/
theorem graphSourceSelfStrip_weight_eq_canonicalCapWeight {input output : (DS).Generators a a}
    (u : JainFirst.NativeInterface.Strip input output) :
    (w (stripClassWithLabels DS a a u)).toMul =
      (w (PolygonClass.disc (X := Ambient) S a (graphSourceSelfStripCappedRelativeClass G φ D a u))).toMul *
        (w ((graphSourceSelfChordReferenceCap G φ D a input).polygonClass S a)).toMul *
        (w ((graphSourceSelfChordReferenceCap G φ D a output).polygonClass S a)).toMul⁻¹ := by
  rw [graphSourceSelfStripCappedRelativeClass,disc_selfBraneSquareCappedRelativeClass,
    ← stripClassWithLabels_self_eq_selfBraneSquareClass DS a u]
  exact selfChord_openWeight_eq S a
    (graphSourceSelfChordReferenceCap G φ D a output)
    (graphSourceSelfChordReferenceCap G φ D a input) w (stripClassWithLabels DS a a u)

include φ in
/-- All ordinary classes of the literal chosen source self pair are in
the relative Hurewicz image, at any basepoint on its own brane. -/
theorem graphSourceSelfBrane_relativeHurewicz_surjective (b : S a) :
    Function.Surjective fun x : RelHomotopyGroup (Fin 1)
        ⟨TopPair.ofSubset (X := Ambient) (S a),b⟩ ↦
      (RelHomotopyGroup.hurewicz Zₘ 1 x).hom 1 := by
  have : SimplyConnectedSpace (Dart E → UnitSphere) := V4.sphereDartProduct_simplyConnected
  have : PathConnectedSpace (S a) := by
    rw [congrFun (V4.decoratedLabels_some G) a]
    exact isPathConnected_iff_pathConnectedSpace.1 (V4.isPathConnected_graphLabels G φ a)
  exact selfBrane_relativeHurewicz_surjective (S a) b

end JainFirst.PaperFaithful.Pearl
