module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.Native
public import JainFirst.Unconditional.ContinuationData.PerturbationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-!
# The same admissible paper families and their original breaking representatives

Every required compact or moving comparison exposes an
`AdmissibleContinuationFamily` with the original negative and positive exact
collars. These consumers use that supplied family's own fields and parameter.
They do not choose a datum, frame, weight, representative, or subsequence.
The quotient constructors below use the literal matched continuation/end pair
appearing in the existing preglue and frame interfaces, preserving its middle
chord. Conversely every point of the native boundary has such a representative.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLimitUniqueness

open Floer JainFirst.NativeInterface.V2 ContinuationData

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {Am Ap : StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M}

/-- Pass the literal negative matched pair to the original native boundary. -/
def negativeBoundaryOfRepresentatives {input : C(ChordInterval, M)}
    {middle output : HamiltonianChord Am Lm₀ Lm₁}
    (centre : ContinuationStrip D lower upper input middle.val)
    (u : {s : Strip Am middle output // s.Nonstationary}) :
    NegativeBoundary D lower upper input output :=
  ⟨middle, centre, stripPoint Am middle output u⟩

/-- Pass the literal positive matched pair to the original native boundary. -/
def positiveBoundaryOfRepresentatives {output : C(ChordInterval, M)}
    {input middle : HamiltonianChord Ap Lp₀ Lp₁}
    (centre : ContinuationStrip D lower upper middle.val output)
    (u : {s : Strip Ap input middle // s.Nonstationary}) :
    PositiveBoundary D lower upper input output :=
  ⟨middle, centre, stripPoint Ap input middle u⟩

/-- No negative boundary point is lost by working with actual matched pairs.
The middle chord and continuation component are retained literally. -/
theorem negativeBoundary_has_representative {input : C(ChordInterval, M)}
    {output : HamiltonianChord Am Lm₀ Lm₁}
    (b : NegativeBoundary D lower upper input output) :
    ∃ u : {s : Strip Am b.1 output // s.Nonstationary},
      negativeBoundaryOfRepresentatives b.2.1 u = b := by
  rcases b with ⟨middle,centre,q⟩
  obtain ⟨u,hu⟩ := Quotient.exists_rep q
  refine ⟨u,?_⟩
  change (⟨middle,centre,Quotient.mk (stripTranslation middle output) u⟩ :
    NegativeBoundary D lower upper input output) = ⟨middle,centre,q⟩
  rw [hu]

/-- The same coverage holds at the positive end with its original supports. -/
theorem positiveBoundary_has_representative {output : C(ChordInterval, M)}
    {input : HamiltonianChord Ap Lp₀ Lp₁}
    (b : PositiveBoundary D lower upper input output) :
    ∃ u : {s : Strip Ap input b.1 // s.Nonstationary},
      positiveBoundaryOfRepresentatives b.2.1 u = b := by
  rcases b with ⟨middle,centre,q⟩
  obtain ⟨u,hu⟩ := Quotient.exists_rep q
  refine ⟨u,?_⟩
  change (⟨middle,centre,Quotient.mk (stripTranslation input middle) u⟩ :
    PositiveBoundary D lower upper input output) = ⟨middle,centre,q⟩
  rw [hu]

variable [FiniteDimensional ℝ E]

/-- Every supplied member of the original admissible continuation family
has unique native interior/broken limits, for arbitrary original boundary
tracks and both complete outer chord paths. All compact and moving paper
constructors supply this same family interface. -/
theorem admissibleFamily_native_limit_unique
    (hω : form.IsNondegenerate) {D₀ : ContinuationData form} {O K : Set M}
    (F : AdmissibleContinuationFamily D₀ Am Ap O K)
    (parameter : JainFirst.Analysis.HilbertParameters)
    {input : HamiltonianChord Ap Lp₀ Lp₁} {output : HamiltonianChord Am Lm₀ Lm₁}
    (w : ℕ → ContinuationStrip (F.data parameter) lower upper input.val output.val)
    {b d : NativeLimit (F.data parameter) lower upper input output}
    (hb : NativeConverges w b) (hd : NativeConverges w d) : b = d :=
  native_limit_unique hω (F.exact_negative parameter) (F.exact_positive parameter) w hb hd

/-- The original index-one selected fibre is a direct restriction of the
same-family theorem, with the caller's full retained index function. -/
theorem admissibleFamily_indexOne_limit_unique
    (hω : form.IsNondegenerate) {D₀ : ContinuationData form} {O K : Set M}
    (F : AdmissibleContinuationFamily D₀ Am Ap O K)
    (parameter : JainFirst.Analysis.HilbertParameters)
    {input : HamiltonianChord Ap Lp₀ Lp₁} {output : HamiltonianChord Am Lm₀ Lm₁}
    (index : ContinuationStrip (F.data parameter) lower upper input.val output.val → ℤ)
    (w : ℕ → {u : ContinuationStrip (F.data parameter) lower upper input.val output.val //
      index u = 1})
    {b d : NativeLimit (F.data parameter) lower upper input output}
    (hb : NativeConverges (fun n ↦ (w n).val) b)
    (hd : NativeConverges (fun n ↦ (w n).val) d) : b = d :=
  native_indexOne_limit_unique hω (F.exact_negative parameter) (F.exact_positive parameter)
    index w hb hd

end JainFirst.Unconditional.ContinuationLimitUniqueness
