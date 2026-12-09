module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.NativePositivePairCommonLift

/-! Choose one of the already supplied actual positive-limit lifts and read the
second candidate on that very same sequence. No matching theorem is assumed
or proved in this output adapter. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O} {input output : D.Generators a b}
  {B : NativeInterface.RelativeClass L}

local notation "Pos" => PositiveFacesOfClass D J μ ![a,b] (unaryInputs D a b input) output B

variable {hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩}
  {d : PolygonDomain 1} {hLa : IsClosed (L a)} {hLb : IsClosed (L b)}

/-- If two positive faces read on the same native quotient sequence, their
full physical limits can be compared on the first witness's literal lift.
Each candidate uses its actual representatives, and no subsequence is taken. -/
theorem NativePositivePairReadback.exists_common_lift
    {f g : Pos} {s : ℕ → StripModuli input output}
    (F : NativePositivePairReadback hData d hLa hLb f s)
    (G : NativePositivePairReadback hData d hLa hLb g s)
    (u : {u : Strip (D.pairData a b) F.triple.1 output // u.Nonstationary})
    (v : {v : Strip (D.pairData a b) input F.triple.1 // v.Nonstationary})
    (u' : {u : Strip (D.pairData a b) G.triple.1 output // u.Nonstationary})
    (v' : {v : Strip (D.pairData a b) input G.triple.1 // v.Nonstationary})
    (hu : stripPoint (D.pairData a b) F.triple.1 output u = F.triple.2.1.val)
    (hv : stripPoint (D.pairData a b) input F.triple.1 v = F.triple.2.2.val)
    (hu' : stripPoint (D.pairData a b) G.triple.1 output u' = G.triple.2.1.val)
    (hv' : stripPoint (D.pairData a b) input G.triple.1 v' = G.triple.2.2.val) :
    ∃ w : ℕ → {w : Strip (D.pairData a b) input output // w.Nonstationary},
      (∀ n, stripPoint (D.pairData a b) input output (w n) = s n) ∧
      StripBrokenConverges (D.pairData a b) (fun n ↦ (w n).val) u.val v.val ∧
      StripBrokenConverges (D.pairData a b) (fun n ↦ (w n).val) u'.val v'.val := by
  obtain ⟨w, hw, hF⟩ := F.converges u v hu hv
  exact ⟨w, hw, hF, G.read_on w hw u' v' hu' hv'⟩

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.NativePositivePairReadback.exists_common_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.NativePositivePairReadback.exists_common_lift
