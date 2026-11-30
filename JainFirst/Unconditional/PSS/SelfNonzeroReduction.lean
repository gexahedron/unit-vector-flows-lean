module

public import JainFirst.Floer.V4.GraphCountConstruction
public import JainFirst.Floer.SplitCohomology
public import JainFirst.UnaryCountComplex
public import JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedCounts
import all JainFirst.Floer.V4.GraphCountConstruction

/-!
# Self-nonvanishing of the literal source category: reduction to one trine factor

The reduced local premise is consumed only through `V4.SourceSelfNonzero C`. This module
proves its two halves on the literal count category from explicit, named hypotheses.

* Edge half (`homCohomology_nontrivial_of_even_generators`, specialized to the literal
  `V3.monotoneCategory` in `monotoneCategory_selfNontrivial_of_even`): if every self chord
  of a label has degree `0` and one exists, the parity-`1` piece of the literal Hom complex is
  zero, so its literal differential vanishes and its even cohomology is the free module on
  the chords. No strip count enters.
* Vertex half (`homCohomology_nontrivial_of_tensorIso`): an isomorphism of the literal Hom
  complex with a finite tensor product of factor complexes (the n-ary split transport, still
  to be constructed from requirement R2) reduces nonvanishing to nonvanishing of each factor.
* The one-factor statement `FactorEvenNonzero` is stated on the literal capped isolated-strip
  count matrix `selfIsolatedStripWeightedCount` of a factor strip datum.

Nothing here constructs a factor datum, the split transport, or a factor comparison.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {k : Type} [Field k] [CharP k 2] {O : Type}
  {Q : ParityLinearQuiver.{0, 0, 0} k O} (C : AInfinityCategory Q)

/-- Nonzero even homology of the two-periodic Hom complex gives nonzero total cohomology. -/
theorem homCohomology_nontrivial_of_even (X : O)
    (h : Nontrivial ((C.homComplex X X).homology 0)) : Nontrivial (C.HomCohomology X X) := by
  let := h
  let : Nontrivial ((C.cohomologyGrading X X).piece 0) :=
    (C.homComplexHomologyEquiv X X 0).injective.nontrivial
  exact (Subtype.val_injective : Function.Injective
    (fun x : (C.cohomologyGrading X X).piece 0 ↦ x.val)).nontrivial

/-- **Vertex reduction.** An isomorphism of the literal Hom complex with a finite tensor
product of factor complexes reduces nonvanishing to the factors. -/
theorem homCohomology_nontrivial_of_tensorIso (X : O) {n : ℕ}
    (Fv : Fin n → FloerTensor.PeriodicComplex k) (e : C.homComplex X X ≅ tensorSelfComplex n Fv)
    (h : ∀ v, Nontrivial ((Fv v).homology 0)) : Nontrivial (C.HomCohomology X X) :=
  homCohomology_nontrivial_of_even C X (splitSelfComplex_even_nontrivial Fv h _ e)

end General

section Even

variable {k : Type} [Field k] [CharP k 2] {O : Type} {G : O → O → Type}
  (deg : ∀ X Y, G X Y → ZMod 2)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) deg)) (a : O)

/-- If every self generator has degree `0`, the odd piece of the Hom complex is zero. -/
theorem homComplex_X_one_eq_zero (h : ∀ g, deg a a g = 0) (x : (C.homComplex a a).X 1) :
    x = 0 := by
  apply Subtype.ext
  have hx : x.val ∈ Finsupp.supported k k {g | deg a a g = 1} := x.2
  rw [Finsupp.mem_supported] at hx
  let v : G a a →₀ k := x.val
  change v = 0
  refine Finsupp.ext fun g ↦ ?_
  by_contra hg
  have hg' : deg a a g = 1 := hx (Finsupp.mem_support_iff.mpr hg)
  rw [h g] at hg'
  exact absurd hg' (by decide)

/-- If every self generator has degree `0`, the literal differential is zero. -/
theorem homComplex_d_eq_zero_of_even (h : ∀ g, deg a a g = 0) (i j : ZMod 2) :
    (C.homComplex a a).d i j = 0 := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases hi with rfl | rfl
  · by_cases hij : (0 : ZMod 2) + 1 = j
    · subst hij
      exact homComplex_X_one_eq_zero deg C a h _
    · rw [(C.homComplex a a).shape 0 j hij]
  · rw [homComplex_X_one_eq_zero deg C a h x, map_zero]
    rfl

/-- With all self generators even, the even homology is the even piece itself. -/
def homologyZeroEquivOfEven (h : ∀ g, deg a a g = 0) :
    (C.homComplex a a).homology 0 ≃ₗ[k] (C.homComplex a a).X 0 :=
  (ShortComplex.HomologyData.ofZeros ((C.homComplex a a).sc 0)
    (homComplex_d_eq_zero_of_even deg C a h _ _)
    (homComplex_d_eq_zero_of_even deg C a h _ _)).left.homologyIso.toLinearEquiv

/-- One even self generator gives nonzero even homology. -/
theorem homComplex_homology_zero_nontrivial_of_even (h : ∀ g, deg a a g = 0) (g : G a a) :
    Nontrivial ((C.homComplex a a).homology 0) := by
  let y : (C.homComplex a a).X 0 :=
    ⟨Finsupp.single g 1, Finsupp.single_mem_supported k 1 (show g ∈ {g | deg a a g = 0} from h g)⟩
  have hy : y ≠ 0 := by
    intro hy0
    have h1 := congrArg (fun z : (C.homComplex a a).X 0 ↦ (show G a a →₀ k from z.val) g) hy0
    simp [y] at h1
  let e := homologyZeroEquivOfEven deg C a h
  exact nontrivial_of_ne (e.symm y) 0 (fun h0 ↦ hy (e.symm.injective (h0.trans (map_zero _).symm)))

/-- **Edge half.** All self generators even and at least one of them: nonzero cohomology. -/
theorem homCohomology_nontrivial_of_even_generators (h : ∀ g, deg a a g = 0)
    (hne : Nonempty (G a a)) : Nontrivial (C.HomCohomology a a) :=
  homCohomology_nontrivial_of_even C a
    (homComplex_homology_zero_nontrivial_of_even deg C a h (Classical.choice hne))

end Even

section Literal

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  (fR : V3.PositiveRigidFiniteness D) [∀ a b, Fintype (D.Generators a b)]
  {k : Type} [Field k] [CharP k 2] (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (hdegree : V3.CountParity D fR) (hboundary : V3.WeightedBoundary D fR w)

/-- **Edge half on the literal count category.** For the literal monotone category of any
geometry `D`, a label all of whose self chords have degree `0`, and which has a self chord,
has nonzero self cohomology. Applied to `S` and `.edge` this is the edge conjunct of
`V4.SourceSelfNonzero`, under requirement R1. -/
theorem monotoneCategory_selfNontrivial_of_even (a : O) (h : ∀ g, D.degree a a g = 0)
    (hne : Nonempty (D.Generators a a)) :
    Nontrivial ((V3.monotoneCategory D fR w hdegree hboundary).HomCohomology a a) :=
  homCohomology_nontrivial_of_even_generators D.degree _ a h hne

end Literal

section Source

/-- **Assembly.** `V4.SourceSelfNonzero` from the edge grading hypothesis (R1) and the vertex
transport and one-factor hypotheses. -/
theorem sourceSelfNonzero_of_evenEdge_of_vertexTensor {G : V2.Label → V2.Label → Type}
    (deg : ∀ X Y, G X Y → ZMod 2)
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    (hR1 : ∀ g, deg .edge .edge g = 0) (hne : Nonempty (G .edge .edge)) {n : ℕ}
    (Fv : Fin n → FloerTensor.PeriodicComplex K)
    (hV : Nonempty (C.homComplex .vertex .vertex ≅ tensorSelfComplex n Fv))
    (hF : ∀ v, Nontrivial ((Fv v).homology 0)) : V4.SourceSelfNonzero C :=
  ⟨homCohomology_nontrivial_of_tensorIso C .vertex Fv (Classical.choice hV) hF,
    homCohomology_nontrivial_of_even_generators deg C .edge hR1 hne⟩

end Source

section Factor

open AlgebraicTopology Set
open JainFirst.Floer.SplitProduct

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) (L : Set M)
  (caps : ∀ g : HamiltonianChord A L L, SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (TopCat.of M)}
  (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L) (ModuleCat.of ℤ (Additive Kˣ)) χ)
  (deg : HamiltonianChord A L L → ZMod 2)
  [Finite (HamiltonianChord A L L)] [∀ x y : HamiltonianChord A L L, Finite (IsolatedStrip x y)]

/-- The literal factor count matrix: the weighted capped count of isolated native strips. -/
def factorCount (x y : HamiltonianChord A L L) : K :=
  selfIsolatedStripWeightedCount A L caps β x y

/-- **The one-factor statement.** The factor count matrix squares to zero in each parity and
the resulting two-periodic complex has nonzero even cohomology. For the vertex half it is
required of every trine factor datum `A_v` on `(Fin 3 → UnitSphere)` with `L = trine`, the
product caps and the trine background of the vertex weights. -/
def FactorEvenNonzero : Prop :=
  ∃ hsq : ∀ p, (FloerCountData.unaryCountDifferential deg (factorCount A L caps β) (p + 1)).comp
      (FloerCountData.unaryCountDifferential deg (factorCount A L caps β) p) = 0,
    Nontrivial ((FloerCountData.unaryCountComplex deg (factorCount A L caps β) hsq).homology 0)

end Factor

end JainFirst.Unconditional.PSS
