module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.NativePositivePairReadback
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryQuotientLimits

/-! Same-sequence consumer: one common choice of actual full native strip
representatives reads all of the positive pair readbacks. The existing
representative transport is reused; no uniqueness is proved here. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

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

variable {hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩}
  {d : PolygonDomain 1} {hLa : IsClosed (L a)} {hLb : IsClosed (L b)}

/-- Every readback may be tested against the very same chosen representatives
of the original quotient sequence. Only the common longitudinal centre can
change; the broken limit pair and the energies remain the actual ones. -/
theorem NativePositivePairReadback.read_on [FiniteDimensional ℝ E] [I.Boundaryless]
    {f : Pos} {s : ℕ → StripModuli input output}
    (F : NativePositivePairReadback hData d hLa hLb f s)
    (w : ℕ → {w : Strip (D.pairData a b) input output // w.Nonstationary})
    (hw : ∀ n, stripPoint (D.pairData a b) input output (w n) = s n)
    (u : {u : Strip (D.pairData a b) F.triple.1 output // u.Nonstationary})
    (v : {v : Strip (D.pairData a b) input F.triple.1 // v.Nonstationary})
    (hu : stripPoint (D.pairData a b) F.triple.1 output u = F.triple.2.1.val)
    (hv : stripPoint (D.pairData a b) input F.triple.1 v = F.triple.2.2.val) :
    StripBrokenConverges (D.pairData a b) (fun n ↦ (w n).val) u.val v.val := by
  have h : CylindricalNativeBrokenLimit s u.val v.val := F.converges u v hu hv
  exact h.read_on w hw

/-- From an equality of full middle chords and equality of the two actual
translation-quotient values, recover equality of the ordered triple, not
merely equality of its signed class. -/
theorem unaryIsolatedOrbitTriples_eq_of_middle_and_points (t t' : Triples)
    (hm : t.1 = t'.1) (hout : HEq t.2.1.val t'.2.1.val)
    (hin : HEq t.2.2.val t'.2.2.val) : t = t' := by
  rcases t with ⟨m, u, v⟩
  rcases t' with ⟨m', u', v'⟩
  change m = m' at hm
  subst m'
  exact congrArg (Sigma.mk m) (Prod.ext (Subtype.ext (eq_of_heq hout)) (Subtype.ext (eq_of_heq hin)))

/-- Conditional output readback: after an independent uniqueness argument
matches the full chord and both ordered quotient points, the same actual
native positive face is recovered. This proves no matching by itself. -/
theorem native_positive_faces_eq_of_matched_readbacks
    {f g : Pos} {s : ℕ → StripModuli input output}
    (F : NativePositivePairReadback hData d hLa hLb f s)
    (G : NativePositivePairReadback hData d hLa hLb g s)
    (hm : F.triple.1 = G.triple.1)
    (hout : HEq F.triple.2.1.val G.triple.2.1.val)
    (hin : HEq F.triple.2.2.val G.triple.2.2.val) :
    f.val = g.val := by
  have h := unaryIsolatedOrbitTriples_eq_of_middle_and_points F.triple G.triple hm hout hin
  exact Subtype.ext (F.tag.trans ((congrArg (fun t : Triples ↦
    Sum.inl (isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2)) h).trans G.tag.symm))

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.NativePositivePairReadback.read_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.NativePositivePairReadback.read_on

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.native_positive_faces_eq_of_matched_readbacks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.native_positive_faces_eq_of_matched_readbacks
