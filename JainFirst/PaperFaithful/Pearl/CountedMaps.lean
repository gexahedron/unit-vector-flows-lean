module

public import JainFirst.PSSPeriodicComparison
public import JainFirst.PSSClassCounts
public import JainFirst.PSSFreeCoefficients
import all JainFirst.PSSClassCounts
import all JainFirst.PSSComparison

/-!
# PSS acceptance on counted maps of the specified complexes

AD05 requires the forward/reverse PSS maps and both inverse homotopies to be maps
of the same pearl and chord complexes with the same relative character. Here every
map is defined by finite class-labelled configurations in specified generator bases.
The six equations refer to those maps, not to freely supplied linear maps or to an
existential vector-space isomorphism.

The configuration families are count presentations. Their realization by native PSS
solutions, capped domains and quotient topologies is still CE01/CE04/AD05. No such
realization or finiteness theorem is asserted here. The compactification lemma applies
only when its supplied interior and ends are the actual PSS moduli and exhaustive ends.

BC12 §2.4.1 states a canonical isomorphism on homology for its specified coefficient
algebras. It does not, as written, identify these maps with our ambient-cocycle-twisted
Hamiltonian-chord maps. Its homology statement is recorded separately in
`SourceStatements`; the stronger native chain-homotopy acceptance here is AD05.
-/

public noncomputable section

open CategoryTheory HomologicalComplex
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- CE04/AD05, construction-existence. A presentation of a geometric map by configurations
and their capped integral classes. No comparison or boundary theorem is a field. -/
structure MapFamily (I J Λ : Type) where
  /-- All rigid configurations from this input to this output. -/
  moduli : I → J → Type
  /-- The capped integral class, with the same reference caps used at every junction. -/
  relClass : ∀ i j, moduli i j → Λ

namespace MapFamily

variable {I J Λ : Type} (D : MapFamily I J Λ)

/-- CE04, construction-existence. All fibres of the counted PSS map are finite. -/
abbrev FiniteFibres : Prop := ∀ i j, Finite (D.moduli i j)

variable [AddCommMonoid Λ] {R : Type} [CommRing R] [Fintype J]

/-- AD05, adaptation. The map is the count of the specified configurations, with its
coefficient specialization fixed before any comparison equation is stated. -/
def map (hf : D.FiniteFibres) (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R) :
    (I →₀ R) →ₗ[R] (J →₀ R) := by
  let : ∀ i j, Finite (D.moduli i j) := hf
  exact PSS.countMap φ D.moduli D.relClass

/-- AD05, adaptation. Every matrix entry retains the specified class count. -/
theorem map_entry (hf : D.FiniteFibres)
    (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R) (i : I) (j : J) :
    D.map hf φ (Finsupp.single i 1) j = φ (Floer.modTwoClassCount (D.relClass i j)) := by
  let : ∀ i j, Finite (D.moduli i j) := hf
  exact PSS.countMap_single_apply φ D.moduli D.relClass i j

variable {P F : Type} [AddCommGroup P] [Module R P] [AddCommGroup F] [Module R F]

/-- AD05, adaptation. Count the same configurations in the specified bases of the actual
complex pieces. Neither a differential equation nor a PSS identity is built into a basis. -/
def basedMap (hf : D.FiniteFibres) (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)
    (bP : Module.Basis I R P) (bF : Module.Basis J R F) : P →ₗ[R] F :=
  bF.repr.symm.toLinearMap.comp ((D.map hf φ).comp bP.repr.toLinearMap)

/-- AD05, adaptation. The coefficient of a counted map in the actual generator bases is
precisely its specialized configuration count. -/
theorem basedMap_entry (hf : D.FiniteFibres)
    (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)
    (bP : Module.Basis I R P) (bF : Module.Basis J R F) (i : I) (j : J) :
    bF.repr (D.basedMap hf φ bP bF (bP i)) j =
      φ (Floer.modTwoClassCount (D.relClass i j)) := by
  let : ∀ i j, Finite (D.moduli i j) := hf
  simpa only [basedMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, Module.Basis.repr_self] using D.map_entry hf φ i j

omit [Fintype J] in
/-- AD05, adaptation. A genuine compactification and class-preserving exhaustive gluing
identify two counts after the very same character specialization. No flatness is used. -/
theorem entry_eq_of_compactification {I' J' : Type} (E : MapFamily I' J' Λ)
    (hf : D.FiniteFibres) (hg : E.FiniteFibres)
    (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R) (i : I) (j : J) (i' : I') (j' : J')
    {Ends : Type} [Finite Ends] (Interior : Λ → Type)
    [∀ B, TopologicalSpace (Interior B)] (endsClass : Ends → Λ)
    (hc : PSS.BoundaryCompactification Interior endsClass)
    (he : PSS.ClassPreservingGluing endsClass
      (Sum.elim (D.relClass i j) (E.relClass i' j'))) :
    φ (Floer.modTwoClassCount (D.relClass i j)) =
      φ (Floer.modTwoClassCount (E.relClass i' j')) := by
  let : ∀ i j, Finite (D.moduli i j) := hf
  let : ∀ i j, Finite (E.moduli i j) := hg
  exact congrArg φ (PSS.classCount_eq_of_compactification_gluing
    Interior endsClass (D.relClass i j) (E.relClass i' j') hc he)

end MapFamily

section BasedComplexes

variable {R : Type} [CommRing R] {ι : Type} {c : ComplexShape ι}
  {P F : HomologicalComplex (ModuleCat.{0} R) c}
  {G : ι → Type} (bP : ∀ p, Module.Basis (G p) R (P.X p))
  (bF : ∀ p, Module.Basis (G p) R (F.X p))

/-- AD05/AD07, adaptation. Equality of differential matrices in specified generator bases.
For a capping change the target basis is rescaled by the specified capping units. This is
an identity of actual differentials, not a pearl--chord equivalence assumption. -/
def DifferentialMatricesAgree : Prop :=
  ∀ p q (i : G p) (j : G q),
    (bP q).repr (P.d p q ((bP p) i)) j =
      (bF q).repr (F.d p q ((bF p) i)) j

/-- AD05/AD07, adaptation. Matching count matrices constructs the coefficient/capping
identification of complexes. It is not obtained from equality of dimensions. -/
def isoOfDifferentialMatrices (h : DifferentialMatricesAgree bP bF) : P ≅ F := by
  let e (p : ι) : P.X p ≃ₗ[R] F.X p := (bP p).repr.trans (bF p).repr.symm
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦ (e p).toModuleIso) ?_
  intro p q _
  apply ModuleCat.hom_ext
  apply (bP p).ext
  intro i
  apply (bF q).repr.injective
  ext j
  change (bF q).repr (F.d p q (e p ((bP p) i))) j =
    (bF q).repr (e q (P.d p q ((bP p) i))) j
  have he (r : ι) (v : P.X r) : (bF r).repr (e r v) = (bP r).repr v := by
    exact (bF r).repr.apply_symm_apply _
  have hei : e p ((bP p) i) = (bF p) i := by
    apply (bF p).repr.injective
    rw [he, Module.Basis.repr_self, Module.Basis.repr_self]
  rw [hei, he]
  exact (h p q i j).symm

end BasedComplexes

section Comparison

variable {R Λ : Type} [CommRing R] [AddCommMonoid Λ]
  (P F : CochainComplex (ModuleCat.{0} R) (ZMod 2)) (GP GF : ZMod 2 → Type)

/-- CE01/CE04/AD05, construction-existence. Count data for the forward and reverse PSS
maps and both inverse homotopies on the specified complexes. All fields are data.
The bases and families must be realized by the native pearl/chord problem; no analytic
realization or comparison theorem is stored here. -/
structure ComparisonData where
  /-- The pearl generator bases. -/
  pearlBasis : ∀ p, Module.Basis (GP p) R (P.X p)
  /-- The chord generator bases, including the fixed capping normalization. -/
  chordBasis : ∀ p, Module.Basis (GF p) R (F.X p)
  /-- Rigid forward PSS configurations. -/
  forward : ∀ p, MapFamily (GP p) (GF p) Λ
  /-- Rigid reverse PSS configurations. -/
  reverse : ∀ p, MapFamily (GF p) (GP p) Λ
  /-- The pearl-side inverse-homotopy configurations. -/
  pearlHomotopy : ∀ p q, MapFamily (GP p) (GP q) Λ
  /-- The chord-side inverse-homotopy configurations. -/
  chordHomotopy : ∀ p q, MapFamily (GF p) (GF q) Λ

namespace ComparisonData

variable {P F GP GF} (D : ComparisonData (Λ := Λ) P F GP GF)

/-- CE04, construction-existence. Finiteness for all four counted comparison families. -/
abbrev FiniteFibres : Prop :=
  (∀ p, (D.forward p).FiniteFibres) ∧ (∀ p, (D.reverse p).FiniteFibres) ∧
    (∀ p q, (D.pearlHomotopy p q).FiniteFibres) ∧
    (∀ p q, (D.chordHomotopy p q).FiniteFibres)

variable [∀ p, Fintype (GP p)] [∀ p, Fintype (GF p)]
  (hf : D.FiniteFibres) (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)

/-- AD05, adaptation. The actual forward count map in the specified generator bases. -/
def forwardMap (p : ZMod 2) : P.X p ⟶ F.X p :=
  ModuleCat.ofHom ((D.forward p).basedMap (hf.1 p) φ (D.pearlBasis p) (D.chordBasis p))

/-- AD05, adaptation. The actual reverse count map in the specified generator bases. -/
def reverseMap (p : ZMod 2) : F.X p ⟶ P.X p :=
  ModuleCat.ofHom ((D.reverse p).basedMap (hf.2.1 p) φ (D.chordBasis p) (D.pearlBasis p))

/-- AD05, adaptation. The pearl inverse-homotopy map is also a count, with fixed classes. -/
def pearlHomotopyMap (p q : ZMod 2) : P.X p ⟶ P.X q :=
  ModuleCat.ofHom ((D.pearlHomotopy p q).basedMap (hf.2.2.1 p q) φ
    (D.pearlBasis p) (D.pearlBasis q))

/-- AD05, adaptation. The chord inverse-homotopy map uses the same coefficient map. -/
def chordHomotopyMap (p q : ZMod 2) : F.X p ⟶ F.X q :=
  ModuleCat.ofHom ((D.chordHomotopy p q).basedMap (hf.2.2.2 p q) φ
    (D.chordBasis p) (D.chordBasis q))

/-- AD05, adaptation. Precisely the six native PSS count identities: two chain-map
equations, both homotopy-degree conditions, and both inverse equations. The maps are
those just defined by counting `D`, with the same specialization `φ` throughout. -/
def BoundaryAcceptance : Prop :=
  PSS.BoundaryIdentities (D.forwardMap hf φ) (D.reverseMap hf φ)
    (D.pearlHomotopyMap hf φ) (D.chordHomotopyMap hf φ)

/-- AD05, adaptation. The counted acceptance equations construct a chain-homotopy
equivalence of these very complexes. No nonvanishing hypothesis is used. -/
def homotopyEquiv (h : D.BoundaryAcceptance hf φ) : HomotopyEquiv P F :=
  PSS.comparison (D.forwardMap hf φ) (D.reverseMap hf φ)
    (D.pearlHomotopyMap hf φ) (D.chordHomotopyMap hf φ) h

variable {k : Type} [Field k]

/-- AD05, adaptation. The same counted maps retain both inverse homotopies under every
ring specialization, including the nonflat specialization of the Laurent variable at one. -/
def specializedHomotopyEquiv (h : D.BoundaryAcceptance hf φ) (ψ : R →+* k) :
    HomotopyEquiv (PSS.specialize ψ P) (PSS.specialize ψ F) :=
  PSS.specializedComparison (D.forwardMap hf φ) (D.reverseMap hf φ)
    (D.pearlHomotopyMap hf φ) (D.chordHomotopyMap hf φ) h ψ

end ComparisonData

end Comparison

section Periodic

variable {k Λ : Type} [Field k] [AddCommMonoid Λ]
  {P F : FloerTensor.PeriodicComplex k} {GP GF : ZMod 2 → Type}
  [∀ p, Fintype (GP p)] [∀ p, Fintype (GF p)]
  (D : ComparisonData (Λ := Λ) P F GP GF) (hf : D.FiniteFibres)
  (φ : AddMonoidAlgebra (ZMod 2) Λ →+* k)

/-- AD05, adaptation. The fixed counted PSS maps discharge `PeriodicComparison`.
Their six analytic boundary equations and their native realization remain open premises. -/
theorem periodicComparison_of_countedAcceptance (h : D.BoundaryAcceptance hf φ) :
    Floer.PeriodicComparison P F := ⟨D.homotopyEquiv hf φ h⟩

/-- AD05, adaptation. The inverse counted PSS map gives the comparison in the direction
used by the graph local-model consumer. -/
theorem periodicComparison_symm_of_countedAcceptance (h : D.BoundaryAcceptance hf φ) :
    Floer.PeriodicComparison F P := ⟨(D.homotopyEquiv hf φ h).symm⟩

end Periodic

end JainFirst.PaperFaithful.Pearl
