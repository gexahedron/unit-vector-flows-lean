module

public import JainFirst.NativeInterface.V2.UnaryCappedCountTransport
public import JainFirst.NativeInterface.V2.MonotoneUnaryCountReadback
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.CurvedAInfinity

/-! The actual positive-count category has the physical capped-strip
matrix entries, with the canonical change of basis at its chord generators. -/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)
  (fR : Floer.V3.PositiveRigidFiniteness D)

include fR in
/-- The same positive-count finiteness witness makes the physical isolated
self-strip fibre finite through the constructed geometric equivalence. -/
theorem positiveRigidFiniteness_selfStrip (a : O) (input output : D.Generators a a)
    (h : UnaryStripRealization D a a) : Finite (IsolatedStrip input output) :=
  (finite_unaryRigid_iff_isolatedStrip D a input output h).mp
    (positiveRigidFiniteness_unary D fR a a input output)

variable {k : Type} [Field k] [CharP k 2] [∀ a b, Fintype (D.Generators a b)]
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (hdegree : Floer.V3.CountParity D fR) (hboundary : Floer.V3.WeightedBoundary D fR w)
  (a : O)
  (caps : ∀ g : D.Generators a a,
    SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1)
  (input output : D.Generators a a) (h : UnaryStripRealization D a a)

local notation "C" => Floer.V3.monotoneCategory D fR w hdegree hboundary
local notation "cappedClass" => selfIsolatedStripCappedClass (D.pairData a a) (L a) caps input output

/-- This is a matrix entry of the original category, using its own finite
rigid fibre and original weight. No separate strip-count identity is assumed. -/
theorem monotoneCategory_unary_entry_cappedStripCount :
    let := positiveRigidFiniteness_selfStrip D fR a input output h
    ((C).m.differential a a (Finsupp.single input 1)) output =
      weightedCount (cappedClass)
        (fun B ↦ characterValue w (PolygonClass.disc (X := TopCat.of M) L a B)) *
          (characterValue w ((caps input).polygonClass L a) *
            (characterValue w ((caps output).polygonClass L a))⁻¹) := by
  dsimp only
  let := positiveRigidFiniteness_unary D fR a a input output
  let := positiveRigidFiniteness_selfStrip D fR a input output h
  have hc := unaryWeightedCount_eq_cappedStripCount D a caps input output w h
  rw [mul_assoc] at hc
  exact (monotoneCategory_unary_entry_weightedCount D fR w hdegree hboundary
    a a input output).trans hc

/-- The same capped sum reads the actual Hom-complex differential, not a
replacement complex. Its source is the original parity-homogeneous chord basis. -/
theorem monotoneCategory_homComplex_unary_entry_cappedStripCount {p : ZMod 2}
    (hp : D.degree a a input = p) :
    let := positiveRigidFiniteness_selfStrip D fR a input output h
    let e : ((FloerCountData.cochainQuiver (R := k) D.degree).grading a a).piece p :=
      ⟨Finsupp.single input 1, Finsupp.single_mem_supported k 1
        (show input ∈ {g | D.degree a a g = p} from hp)⟩
    (show ((FloerCountData.cochainQuiver (R := k) D.degree).grading a a).piece (p + 1) from
      ((C).homComplex a a).d p (p + 1) e).val output =
      weightedCount (cappedClass)
        (fun B ↦ characterValue w (PolygonClass.disc (X := TopCat.of M) L a B)) *
          (characterValue w ((caps input).polygonClass L a) *
            (characterValue w ((caps output).polygonClass L a))⁻¹) := by
  dsimp only
  rw [(C).homComplex_d_apply a a p]
  exact monotoneCategory_unary_entry_cappedStripCount D fR w hdegree hboundary
    a caps input output h

end JainFirst.NativeInterface.V2
