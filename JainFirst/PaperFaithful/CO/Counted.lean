module

public import JainFirst.Floer.V3.MixedCounts
public import JainFirst.HochschildBarClosedOpen
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PolygonFilling
import all JainFirst.FloerCountData
import all JainFirst.HochschildBarClosedOpen
import all JainFirst.HochschildBarStasheff
import all JainFirst.HochschildBarGrading
import all JainFirst.ParityHochschild

/-!
# Interior-marked counts on a fixed chord datum

CE07 (construction-existence) supplies perturbations on discs with one interior mark,
their topological end expansions, and finite isolated incidence fibres. These are data
on the actual native polygon carrier. The boundary chords and their parities are those
of `D`; perturbations may depend on the interior mark. In particular, this construction
does not pretend that unmarked regular perturbations are regular for incidence problems.

AD08 (adaptation) contains the index and compactified-boundary identities. They are
separate Props, not fields of the perturbation data. Counts retain integral polygon
classes before the same multiplicative character is applied. Everything is in
characteristic two. Nullary CO counts are included, unlike nullary Fukaya operations.

The restricted map has the actual parity Hochschild complex as target. Its Taylor
coefficients are finite weighted counts at every arity, including repeated inputs.
Identifying the free incidence model of the quantum source with geometric quantum
cohomology, and proving the marked count identities, remain open.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.HochschildBar
open scoped BigOperators ContDiff Manifold Topology TensorProduct

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

/-- CE07, construction-existence: an exposed parity Hochschild complex presentation. -/
def countedComplex {R B : Type} [CommRing R] [CharP R 2]
    [AddCommGroup B] [Module R B] (Δ : B →ₗ[R] B ⊗[R] B)
    (G : InternalGrading R B (ZMod 2)) (b : ParityHochschild.cochains Δ G (2 : ZMod 2))
    (hb : b.val ∘ₗ b.val = 0) : CochainComplex (ModuleCat R) (ZMod 2) :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (ParityHochschild.cochains Δ G p))
    (fun p ↦ ModuleCat.ofHom (ParityHochschild.differential b p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      exact LinearMap.ext (ParityHochschild.differential_square b hb p))

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)

/-- CE07, construction-existence: an uncompactified disc domain with one interior mark. -/
abbrev MarkedDomain (n : ℕ) := PolygonDomain n × openDisc

/-- CE07, construction-existence: actual perturbation and filling choices. No regularity,
count identity, map comparison or generation theorem is a field of this structure. -/
structure DiscChoices (_D : FloerGeometry (form := form) L) where
  /-- Perturbations on all interior-marked domains and all boundary label paths. -/
  perturbation : ∀ n (_X : Fin (n + 1) → O) (s : MarkedDomain n), PolygonData s.1 form
  /-- Expansions compactifying the strip ends of those same perturbations. -/
  expansion : ∀ n X s, PolygonExpansion (perturbation n X s)

variable (P : DiscChoices D) {n : ℕ} (X : Fin (n + 1) → O)
  (ends : Fin (n + 1) → C(ChordInterval, M))

/-- CE07, construction-existence: the marked perturbations use the pair datum of `D`
on every end. This is equality of pulled-back one-forms, including the Jacobian of
the strip chart, and equality of almost complex structures on the whole half-strip. -/
def MarkedMatchesEnds : Prop :=
  ∀ n (X : Fin (n + 1) → O) (s : MarkedDomain n) (i : Fin (n + 1)),
    let aux := P.perturbation n X s
    let pair := D.stripDataAtEnd X i
    let e := aux.endChart i
    let U := endHalfStrip (decide (i = 0))
    ∀ z ∈ U, ∀ x : M,
      (∀ v : ℝ × ℝ,
        let w := fderivWithin ℝ e.toFun U z v
        w.re * aux.hamiltonianReal (e.toFun z) x +
          w.im * aux.hamiltonianImag (e.toFun z) x =
          v.2 * pair.hamiltonian (z.2, x)) ∧
      (aux.complexStructure (e.toFun z)).toEndomorphism x =
        pair.complexStructure.tangentEndomorphism (z.2, x)

/-- CE07, construction-existence: the one-form is zero on boundary tangents. -/
def MarkedZeroBoundaryForm : Prop :=
  ∀ n (X : Fin (n + 1) → O) (s : MarkedDomain n) i z, z ∈ s.1.side i → ∀ x : M,
    let aux := P.perturbation n X s
    (Complex.I * z).re * aux.hamiltonianReal z x +
      (Complex.I * z).im * aux.hamiltonianImag z x = 0

/-- CE07, construction-existence: native filled solutions with the prescribed actual chords.
There is no stationary-strip exclusion: the interior mark stabilizes the CO domain. -/
abbrev MarkedConfiguration :=
  Σ s : MarkedDomain n, FilledPolygon (P.expansion n X s) (L ∘ FloerGeometry.sideLabels X)
    ends

/-- CE07, construction-existence: the integral class of the actual filled marked map. -/
def configurationClass (u : MarkedConfiguration D P X ends) :
    PolygonClass (TopCat.of M) L :=
  u.2.normalizedPolygonClassWithLabels L (FloerGeometry.sideLabels X)

/-- CE07, construction-existence: evaluation at the interior mark of the solution. -/
def interiorEvaluation (u : MarkedConfiguration D P X ends) : M :=
  u.2.solution.toFun u.1.2.val

/-- CE07, construction-existence: reparametrization must preserve the class without
adjoining class equality to the relation. This is needed when identifying the quotient
with a published moduli space; the classwise quotient alone does not prove it. -/
def MarkedClassInvariant : Prop :=
  ∀ n (X : Fin (n + 1) → O) (ends : Fin (n + 1) → C(ChordInterval, M))
    (u v : MarkedConfiguration D P X ends) (f : DiscAutomorphism),
    (∀ i, f.toFun (u.1.1.puncture i) = v.1.1.puncture i) →
    f.toFun u.1.2.val = v.1.2.val →
    EqOn u.2.solution.toFun (v.2.solution.toFun ∘ f.toFun) u.1.1.surface →
    configurationClass D P X ends u = configurationClass D P X ends v

/-- CE07, construction-existence: every counted representative solves the literal native
Hamiltonian-perturbed Cauchy-Riemann equation, not an assigned residual operator. -/
theorem marked_solves (u : MarkedConfiguration D P X ends) (z : ℂ) (hz : z ∈ openDisc) :
    (P.perturbation n X u.1).derivative u.2.solution.toFun z Complex.I =
      (P.perturbation n X u.1).complexStructure z (u.2.solution.toFun z)
        ((P.perturbation n X u.1).derivative u.2.solution.toFun z 1) :=
  u.2.solution.equation z hz

variable {A : Type} (incidence : A → Set M) (a : A)

/-- CE07, construction-existence: incidence is imposed on the actual marked evaluation. -/
abbrev IncidenceConfiguration :=
  {u : MarkedConfiguration D P X ends // interiorEvaluation D P X ends u ∈ incidence a}

/-- CE07, construction-existence: topology of domain parameters and uniformly convergent
filled maps, restricted to the incidence locus. -/
instance incidenceConfigurationTopology :
    TopologicalSpace (IncidenceConfiguration D P X ends incidence a) :=
  .induced (fun u ↦ (u.val.1.1.angle, u.val.1.2.val, u.val.2.map)) inferInstance

/-- CE07, construction-existence: the actual conformal marked-map relation. -/
def markedRelation (u v : IncidenceConfiguration D P X ends incidence a) : Prop :=
  ∃ f : DiscAutomorphism,
    (∀ i, f.toFun (u.val.1.1.puncture i) = v.val.1.1.puncture i) ∧
    f.toFun u.val.1.2.val = v.val.1.2.val ∧
    EqOn u.val.2.solution.toFun (v.val.2.solution.toFun ∘ f.toFun) u.val.1.1.surface ∧
    configurationClass D P X ends u.val = configurationClass D P X ends v.val

/-- CE07, construction-existence: conformal reparametrization preserves the interior mark,
all punctures, the solution and its integral class. Class invariance without adjoining
the last equality is a separate analytic/topological obligation. -/
def incidenceSetoid : Setoid (IncidenceConfiguration D P X ends incidence a) where
  r := markedRelation D P X ends incidence a
  iseqv := by
    refine ⟨fun u ↦ ⟨DiscAutomorphism.refl, fun _ ↦ rfl, rfl, fun _ _ ↦ rfl, rfl⟩,
      ?_, ?_⟩
    · rintro u v ⟨f, hf, hp, hu, hB⟩
      have hg (i : Fin (n + 1)) :
          f.invFun (v.val.1.1.puncture i) = u.val.1.1.puncture i := by
        rw [← hf i]
        exact f.inverse.1
          (Metric.sphere_subset_closedBall (u.val.1.1.puncture_mem_discBoundary i))
      refine ⟨f.symm, hg, ?_, ?_, hB.symm⟩
      · rw [← hp]
        exact f.inverse.1 (Metric.ball_subset_closedBall u.val.1.2.property)
      · intro w hw
        have hmem := v.val.1.1.mapsTo_surface_of_punctures f.symm hg hw
        exact ((hu hmem).trans
          (congrArg v.val.2.solution.toFun (f.inverse.2 hw.1))).symm
    · rintro u v w ⟨f, hf, hp, hu, hB⟩ ⟨g, hg, hq, hv, hC⟩
      refine ⟨f.trans g, fun i ↦ (congrArg g.toFun (hf i)).trans (hg i),
        (congrArg g.toFun hp).trans hq, ?_, hB.trans hC⟩
      intro t ht
      exact (hu ht).trans (hv (u.val.1.1.mapsTo_surface_of_punctures f hf ht))

/-- CE07, construction-existence: the actual interior-marked incidence quotient. -/
def IncidenceModuli := Quotient (incidenceSetoid D P X ends incidence a)

/-- CE07, construction-existence: the quotient topology, not a chosen discrete topology. -/
instance incidenceModuliTopology :
    TopologicalSpace (IncidenceModuli D P X ends incidence a) :=
  inferInstanceAs (TopologicalSpace (Quotient (incidenceSetoid D P X ends incidence a)))

/-- CE07, construction-existence: the class descends on the classwise native quotient. -/
def moduliClass : IncidenceModuli D P X ends incidence a → PolygonClass (TopCat.of M) L :=
  Quotient.lift (fun u ↦ configurationClass D P X ends u.val) fun _ _ h ↦ by
    obtain ⟨_, _, _, _, hB⟩ := h
    exact hB

/-- CE07, construction-existence: rigid means isolated in the incidence quotient. Regularity
must identify these points with expected dimension zero before applying source theorems. -/
abbrev RigidIncidence :=
  {u : IncidenceModuli D P X ends incidence a // IsOpen ({u} : Set _)}

omit ends a in
/-- CE07, construction-existence: precisely the finite fibres used in the CO count. -/
def IncidenceFinite : Prop :=
  ∀ a n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    Finite (RigidIncidence D P X (D.endPaths X x z) incidence a)

variable (f : IncidenceFinite D P incidence)

/-- CE07, construction-existence: finite class-refined marked counts, including arity zero. -/
def classCounts : FloerCountData (AddMonoidAlgebra (ZMod 2)
    (PolygonClass (TopCat.of M) L)) O D.Generators where
  coeff n X x z :=
    letI := f a n X x z
    modTwoClassCount (fun u : RigidIncidence D P X (D.endPaths X x z) incidence a ↦
      moduliClass D P X (D.endPaths X x z) incidence a u.val)

variable {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ)

/-- AD08, adaptation: the SAME character used by the chord operations weights marked maps.
This is a definition by specialization of the integral class count, not a free function. -/
def counts : FloerCountData R O D.Generators :=
  (classCounts D P incidence a f).map (ringWeightSpecialization w)

/-- AD08, adaptation: nonzero coefficients satisfy the marked index-parity equation.
For the even quantum generators of a sphere product it is `|out| = sum |in| - n`. -/
def CountParity : Prop :=
  ∀ a, (counts D P incidence a f w).RespectsParity D.degree

variable [∀ X Y, Fintype (D.Generators X Y)]

/-- CE07, construction-existence: the actual weighted Taylor coderivation at one object. -/
def rawRestricted (T : O) :
    Module.End R (TensorWords R (D.Generators T T →₀ R)) :=
  barDifferential (endOperations ((counts D P incidence a f w).operations D.degree) T)

/-- AD08, adaptation: the marked boundary identity on the actual bar complex. Its two
terms correspond to a boundary break outside or inside the marked component. -/
def ClosedOpenBoundary
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree)) (T : O) : Prop :=
  ∀ a, (barCochain C.toCurvedAInfinityCategory T).val ∘ₗ
      rawRestricted D P incidence a f w T +
    rawRestricted D P incidence a f w T ∘ₗ
      (barCochain C.toCurvedAInfinityCategory T).val = 0


/-- AD08, adaptation: the actual count coderivation has even Hochschild parity. -/
def restrictedCochain (hpar : CountParity D P incidence f w) (T : O) :
    ParityHochschild.cochains (TensorWords.deconcatenation R (D.Generators T T →₀ R))
      (wordGrading ((FloerCountData.cochainQuiver (R := R) D.degree).grading T T)) 0 := by
  refine ⟨rawRestricted D P incidence a f w T, ?_⟩
  have h := coderiv_mem_cochains _ (fun _ _ _ hz ↦ taylorMap_endOperations_mem
    (FloerCountData.operations_respectsGrading _ (hpar a)) T _ _ hz)
  simpa only [rawRestricted, barDifferential_eq, show (2 : ZMod 2) = 0 by decide] using h

variable (hpar : CountParity D P incidence f w)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := R) D.degree))
  (T : O) (hboundary : ClosedOpenBoundary D P incidence f w C T)

/-- CE07, construction-existence: the parity Hochschild complex of the actual chord
algebra, with the explicit commutator differential. This exposed presentation is used
because the older public `ParityHochschild.complex` does not expose its object formula. -/
abbrev restrictedComplex : CochainComplex (ModuleCat R) (ZMod 2) :=
  countedComplex (TensorWords.deconcatenation R (D.Generators T T →₀ R))
    (wordGrading ((FloerCountData.cochainQuiver (R := R) D.degree).grading T T))
    (barCochain C.toCurvedAInfinityCategory T) (barCochain_sq _ _)

include hboundary in
/-- AD08, adaptation: the marked boundary identity makes the counted cochain closed. -/
theorem restrictedCochain_closed :
    ParityHochschild.differential (barCochain C.toCurvedAInfinityCategory T) 0
      (restrictedCochain D P incidence a f w hpar T) = 0 := by
  apply Subtype.ext
  exact hboundary a

/-- CE07, construction-existence: the ACTUAL restricted CO map. The free incidence source
is identified with geometric quantum cohomology only by a separate AD08 comparison. -/
def closedOpen : (A →₀ R) →ₗ[R] (restrictedComplex D C T).homology 0 :=
  Finsupp.linearCombination R fun a ↦
    cocycleClass (restrictedComplex D C T) 0
      (restrictedCochain D P incidence a f w hpar T)
      (restrictedCochain_closed D P incidence a f w hpar C T hboundary)

/-- CE07, construction-existence: the actual nullary marked count as a chord cocycle. -/
def nullaryCycle : C.Cycles T T :=
  ⟨ParityHochschild.nullaryComponent
    (restrictedCochain D P incidence a f w hpar T), LinearMap.mem_ker.mpr (by
      have h := congrArg ParityHochschild.nullaryComponent
        (restrictedCochain_closed D P incidence a f w hpar C T hboundary)
      rw [nullaryComponent_hochschildDifferential, map_zero] at h
      exact h)⟩

/-- CE07, construction-existence: the ACTUAL length-zero map uses the nullary coefficient
of the same counted CO cochain, rather than an independently supplied function. -/
def closedOpenZero : (A →₀ R) →ₗ[R] C.HomCohomology T T :=
  Finsupp.linearCombination R fun a ↦
    C.cohomologyClass T T (nullaryCycle D P incidence a f w hpar C T hboundary)

/-- AD08, adaptation: every nullary count for an even quantum input is an even cycle. -/
theorem nullaryCycle_even :
    (nullaryCycle D P incidence a f w hpar C T hboundary).val ∈
      ((FloerCountData.cochainQuiver (R := R) D.degree).grading T T).piece 0 :=
  nullaryComponent_mem (restrictedCochain D P incidence a f w hpar T)

/-- AD08, adaptation: the length-zero cochain is exactly the nullary weighted count. -/
theorem nullary_restrictedCochain :
    ParityHochschild.nullaryComponent
      (restrictedCochain D P incidence a f w hpar T) =
      (counts D P incidence a f w).generatorValue ![T] (fun i ↦ i.elim0) := by
  rw [nullaryComponent_eq]
  change wordLetter (barDifferential _ 1) = _
  rw [barDifferential_one, wordLetter_letterWord]
  rw [endOperations_zero]
  change (counts D P incidence a f w).operations D.degree 0 ![T]
    (fun i ↦ i.elim0) = _
  exact FloerCountData.operations_on_generators _ _ ![T] (fun i ↦ i.elim0)

end JainFirst.PaperFaithful.CO
