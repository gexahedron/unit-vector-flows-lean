module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceMultiplicityCore
public import JainFirst.Unconditional.NativeStripConvergence.Carriers

/-! Consumer-side readback for the positive native uniqueness problem. Two
positive limits are read on the *same* original unary quotient sequence.
This module does not compare distinct broken limits analytically. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence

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

local notation "Triples" => UnaryIsolatedOrbitTriples D a b input output
local notation "Pos" => PositiveFacesOfClass D J μ ![a,b] (unaryInputs D a b input) output B
local notation "Q" => D.OneDimensionalPolygons ![a,b] (unaryInputs D a b input) output B

variable (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))

/-- This packet remembers the full original middle chord, both of the actual
ordered translation-quotient points, the unchanged signed class and literal
original face tag. Its convergence uses every representative of those two
points on the same already specified unary quotient sequence. -/
structure NativePositivePairReadback (f : Pos) (s : ℕ → StripModuli input output) where
  triple : Triples
  tag : f.val.val = Sum.inl
    (isolatedFace hData d hLa hLb triple.1 triple.2.1 triple.2.2)
  signed_class : unaryIsolatedOrbitTripleClass triple = B
  converges :
    ∀ (u : {u : Strip (D.pairData a b) triple.1 output // u.Nonstationary})
      (v : {v : Strip (D.pairData a b) input triple.1 // v.Nonstationary}),
      stripPoint (D.pairData a b) triple.1 output u = triple.2.1.val →
      stripPoint (D.pairData a b) input triple.1 v = triple.2.2.val →
      ModuliBrokenConverges (D.pairData a b) s u.val v.val

section Dictionary

variable [Nonempty (FullBuilding D J)] (hU : UnaryComponentStable D J)
  (stat : ∀ n (X : Fin (n+1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)

local notation "Assign" => assembledFaceBuildings D J μ hU stat

local notation "ProjU" => unaryPolygonStripPoint hData d hLa hLb input output B

/-- An exact positive native limit gives the original two-level quotient read
on the given sequence. F4 supplies the analytic dictionary; we retain the
full class and literal positive tag for its subsequent uniqueness consumer. -/
theorem native_positive_pair_readback [CompactSpace M]
    (hTP : TwoPointCharts I M) (hend : a ≠ b ∨ output.val ≠ input.val)
    (seq : ℕ → Q) (f : Pos)
    (hf : nativeConv Assign ![a,b] (unaryInputs D a b input) output B seq (Sum.inr f.val)) :
    Nonempty (NativePositivePairReadback hData d hLa hLb f (fun n ↦ ProjU (seq n))) := by
  obtain ⟨p, hp⟩ := f.property
  obtain ⟨m, left, right, hPair⟩ := exists_isolatedFace hData d hLa hLb p
  let t : Triples := ⟨m, left, right⟩
  have hTag : f.val.val =
      Sum.inl (isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2) :=
    hp.trans (congrArg Sum.inl hPair)
  have hClass := (congrArg
    (Floer.V2.stableEndClass D J μ ![a,b] (unaryInputs D a b input) output) hTag).symm.trans
      f.val.property
  have hT : unaryIsolatedOrbitTripleClass t = B :=
    (stableEndClass_isolatedOrbitTriple (J := J) (μ := μ) hData d hLa hLb t).symm.trans hClass
  exact ⟨⟨t, hTag, hT, fun u v hu hv ↦
    hdictRead_assembled_isolated hData hTP hU stat d hLa hLb f.val
      t.1 t.2.1 t.2.2 hTag u v hu hv hend seq hf⟩⟩

/-- Both actual positive limits are compared on the same literal original
unary quotient sequence, with no additional subsequence or replacement data. -/
theorem two_native_positive_pair_readbacks [CompactSpace M]
    (hTP : TwoPointCharts I M) (hend : a ≠ b ∨ output.val ≠ input.val)
    (seq : ℕ → Q) (f g : Pos)
    (hf : nativeConv Assign ![a,b] (unaryInputs D a b input) output B seq (Sum.inr f.val))
    (hg : nativeConv Assign ![a,b] (unaryInputs D a b input) output B seq (Sum.inr g.val)) :
    Nonempty (NativePositivePairReadback hData d hLa hLb f (fun n ↦ ProjU (seq n)) ×
      NativePositivePairReadback hData d hLa hLb g (fun n ↦ ProjU (seq n))) := by
  obtain ⟨F⟩ := native_positive_pair_readback hData d hLa hLb hU stat hTP hend seq f hf
  obtain ⟨G⟩ := native_positive_pair_readback hData d hLa hLb hU stat hTP hend seq g hg
  exact ⟨⟨F, G⟩⟩

end Dictionary

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.two_native_positive_pair_readbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.two_native_positive_pair_readbacks
