module

public import JainFirst.Unconditional.BrokenEndAcceptance.Core
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveTailCutoff
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.V2.Bubbling

/-! The paper's positive unary boundary multiplicity: each actual broken face in the
signed class has precisely one middle chord and two ordered original isolated strip
orbits. This counts only the positive summand, not the stationary-disc faces. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Unconditional.NativeStripChainConvergence
open JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O} {input output : D.Generators a b}
  {B : NativeInterface.RelativeClass L}

/-- The actual full middle chord and the output-side and input-side isolated
translation orbits, in the order of the published unary face construction. -/
abbrev UnaryIsolatedOrbitTriples (D : NativeInterface.Geometry (form := form) L)
    (a b : O) (input output : D.Generators a b) :=
  Σ m : D.Generators a b, IsolatedStrip m output × IsolatedStrip input m

/-- The actual signed class on an original translation orbit, labelled by the original
two branes. Its definition descends to the quotient before any face is built. -/
def nativeUnaryStripOrbitClass (q : StripModuli input output) : NativeInterface.RelativeClass L :=
  stripClassIntoLabels L a b q.polygonClass

theorem nativeUnaryStripOrbitClass_stripPoint
    (u : {u : Strip (D.pairData a b) input output // u.Nonstationary}) :
    nativeUnaryStripOrbitClass (D := D) (a := a) (b := b) (stripPoint (D.pairData a b) input output u) =
      stripClassWithLabels D a b u.val := by
  change stripClassIntoLabels L a b (StripModuli.polygonClass
    (Quotient.mk (stripTranslation input output) u)) = _
  rw [StripModuli.polygonClass_mk, stripClassIntoLabels_eq L a b D u.val]

/-- Sum of the original input-side and output-side signed strip classes, on the two
specified isolated orbits and with the original brane labels. -/
def unaryIsolatedOrbitTripleClass (t : UnaryIsolatedOrbitTriples D a b input output) :
    NativeInterface.RelativeClass L :=
  nativeUnaryStripOrbitClass (D := D) (a := a) (b := b) t.2.2.val +
    nativeUnaryStripOrbitClass (D := D) (a := a) (b := b) t.2.1.val

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))

local notation "Triples" => UnaryIsolatedOrbitTriples D a b input output
local notation "Positive" => Floer.V2.PositiveBroken D ![a,b] (unaryInputs D a b input) output
local notation "Pos" => PositiveFacesOfClass D J μ ![a,b] (unaryInputs D a b input) output B
local notation "ClassTriples" => {t : Triples // unaryIsolatedOrbitTripleClass t = B}

/-- The exact class of the literal positive face, compared to the independent
translation-quotient class of its original strip pair. -/
theorem positiveBrokenClass_isolatedOrbitTriple (t : Triples) :
    Floer.V2.positiveBrokenClass D ![a,b] (unaryInputs D a b input) output
      (isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2) =
        unaryIsolatedOrbitTripleClass t := by
  let u := Quotient.out t.2.1.val
  let v := Quotient.out t.2.2.val
  have hu : stripPoint (D.pairData a b) t.1 output u = t.2.1.val :=
    Quotient.out_eq t.2.1.val
  have hv : stripPoint (D.pairData a b) input t.1 v = t.2.2.val :=
    Quotient.out_eq t.2.2.val
  rw [positiveBrokenClass_isolatedFace hData d hLa hLb _ _ u v hu hv]
  unfold unaryIsolatedOrbitTripleClass
  rw [← hu, ← hv, nativeUnaryStripOrbitClass_stripPoint, nativeUnaryStripOrbitClass_stripPoint]

theorem stableEndClass_isolatedOrbitTriple (t : Triples) :
    Floer.V2.stableEndClass D J μ ![a,b] (unaryInputs D a b input) output
      (Sum.inl (isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2)) =
        unaryIsolatedOrbitTripleClass t := by
  unfold Floer.V2.stableEndClass
  exact positiveBrokenClass_isolatedOrbitTriple hData d hLa hLb t

/-- Literal inclusion of an original broken pair into the native positive class fibre. -/
def isolatedOrbitTriplePositiveFace (t : ClassTriples) : Pos :=
  let p : Positive := isolatedFace hData d hLa hLb t.val.1 t.val.2.1 t.val.2.2
  ⟨⟨Sum.inl p, (stableEndClass_isolatedOrbitTriple (J := J) (μ := μ)
    hData d hLa hLb t.val).trans t.property⟩, ⟨p, rfl⟩⟩

variable (hU : UnaryComponentStable D J)
  (hInjectivity : Injective (fun t : UnaryIsolatedOrbitTriples D a b input output ↦
    positiveFaceBuilding D J ![a,b] (unaryInputs D a b input) output hU
      (isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2)))

/-- The fixed-class positive multiplicity is the number of exact broken pairs. The
injectivity input here is precisely the published injection of these same literal
triples into their positive full buildings; no sequence uniqueness is required. -/
def isolatedOrbitTriplePositiveFaceEquiv : ClassTriples ≃ Pos := by
  refine Equiv.ofBijective (isolatedOrbitTriplePositiveFace hData d hLa hLb) ⟨?_, ?_⟩
  · intro t t' h
    have htag := congrArg (fun f : Pos ↦ f.val.val) h
    change Sum.inl (isolatedFace hData d hLa hLb t.val.1 t.val.2.1 t.val.2.2) =
      Sum.inl (isolatedFace hData d hLa hLb t'.val.1 t'.val.2.1 t'.val.2.2) at htag
    have hface := Sum.inl.inj htag
    exact Subtype.ext (hInjectivity (congrArg
      (positiveFaceBuilding D J ![a,b] (unaryInputs D a b input) output hU) hface))
  · intro f
    obtain ⟨p, htag⟩ := f.property
    obtain ⟨m, u, v, hp⟩ := exists_isolatedFace hData d hLa hLb p
    let t : Triples := ⟨m, u, v⟩
    have hTag : f.val.val = Sum.inl (isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2) :=
      htag.trans (congrArg Sum.inl hp)
    have hClass := (congrArg
      (Floer.V2.stableEndClass D J μ ![a,b] (unaryInputs D a b input) output) hTag).symm.trans
        f.val.property
    have hTriple : unaryIsolatedOrbitTripleClass t = B :=
      (stableEndClass_isolatedOrbitTriple (J := J) (μ := μ) hData d hLa hLb t).symm.trans hClass
    exact ⟨⟨t, hTriple⟩, Subtype.ext (Subtype.ext hTag.symm)⟩

/-- The forward equivalence retains the precise original face tag, not just its cardinality. -/
theorem isolatedOrbitTriplePositiveFaceEquiv_apply (t : ClassTriples) :
    ((isolatedOrbitTriplePositiveFaceEquiv (J := J) (μ := μ) (B := B) hData d hLa hLb hU hInjectivity t).val).val =
      Sum.inl (isolatedFace hData d hLa hLb t.val.1 t.val.2.1 t.val.2.2) := rfl

include hData d hLa hLb hU hInjectivity in
/-- Equality of the number of positive boundary faces and the number of original
broken isolated pairs in the given signed class. -/
theorem positiveNativeFace_natCard_eq_isolatedOrbitTriples :
    Nat.card Pos = Nat.card ClassTriples :=
  (Nat.card_congr (isolatedOrbitTriplePositiveFaceEquiv
    (J := J) (μ := μ) (B := B) hData d hLa hLb hU hInjectivity)).symm

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveBrokenClass_isolatedOrbitTriple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveBrokenClass_isolatedOrbitTriple

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.isolatedOrbitTriplePositiveFaceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.isolatedOrbitTriplePositiveFaceEquiv

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveNativeFace_natCard_eq_isolatedOrbitTriples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveNativeFace_natCard_eq_isolatedOrbitTriples
