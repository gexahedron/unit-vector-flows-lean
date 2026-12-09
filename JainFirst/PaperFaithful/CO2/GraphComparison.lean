module

public import JainFirst.PaperFaithful.CO2.CountComparison
public import JainFirst.PaperFaithful.CO2.SmithTransfer
public import JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO2.CountComparison
import all JainFirst.PaperFaithful.CO2.SmithTransfer
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.Floer.V2.Perturbations

/-!
# The actual graph CO maps through the explicit Koszul calculation

The maps in these conclusions are the native counted maps of the unchanged decorated
chord datum, with their original pinned characters. The quantum presentation and the
local algebra map are constructed in CO2. The remaining torus input is a chain
quasi-isomorphism and the displayed incidence-basis comparison. Smith transfer is then
applied once to its own source maps, with explicit basis identifications of both arrows.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.EquatorJacobian
open JainFirst.CliffordClosedOpen JainFirst.PaperFaithful.CO
open scoped BigOperators Classical

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance graphComparisonUniversalGenerators :
    ∀ X Y : Unit, Fintype ((universalGeometry G D).Generators X Y) :=
  fun _ _ ↦ inferInstanceAs (Fintype (D.Generators none none))

variable (pole : Dart E → UnitSphere)
  (fT : PositiveRigidFiniteness (universalGeometry G D))
  (hT : V3.CountParity (universalGeometry G D) fT)
  (hbT : RingWeightedBoundary (universalGeometry G D) fT (universalWeight G q βV βE))
  (PT : DiscChoices (universalGeometry G D))
  (fCOT : IncidenceFinite (universalGeometry G D) PT (quantumIncidence pole))
  (hCOTpar : CO.CountParity (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE))
  (hCOTbdy : ClosedOpenBoundary (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE) (universalCategory G q βV βE D fT hT hbT) ())

local notation "Rhat" => Completion (criticalRoots q)
local notation "CT" => universalCategory G q βV βE D fT hT hbT
set_option quotPrecheck false in
local notation "dq" => (CT).m.differential () ()
local notation "qK" => (fun i ↦ (q i : K))
local notation "rawCO" =>
  completedGraphCOZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
local notation "CK" => completedTorusComplex (criticalRoots q) (koszulComplex (Dart E) qK)
local notation "dK" => periodicTotalDifferential CK
local notation "hdK" => periodicTotalDifferential_sq CK

local instance graphComparisonGroundModule (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)

local instance graphComparisonGroundTower (N : ModuleCat Rhat) : IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

local instance graphComparisonSourceGenerators :
    ∀ X Y : V2.Label, Fintype ((sourceGeometry G D).Generators X Y) :=
  fun X Y ↦ inferInstanceAs (Fintype (D.Generators (some X) (some Y)))

/-- The residual torus nonvanishing target already follows from an injective local
chain comparison. No marked CO data or incidence count identity is needed here. -/
theorem universalTorusSelfNonzero_of_Koszul_injective
    (p : PeriodicTotal CK →ₗ[Rhat]
      (FloerCountData.cochainQuiver (R := Rhat) (universalGeometry G D).degree).hom () ())
    (hp : p ∘ₗ dK = dq ∘ₗ p)
    (hinj : Function.Injective (homologyMap p hdK ((CT).differential_sq () ()) hp)) :
    Nontrivial ((CT).HomCohomology () ()) :=
  koszulTarget_nontrivial_of_injective qK (criticalRoots q) (criticalRoots_sq q)
    dq ((CT).differential_sq () ()) p hp hinj

/-- The precise pearl/Koszul-to-chord comparison still required from native geometry.
The source basis and local incidence map are the fixed constructions of CO2. -/
def UniversalTorusComparison : Prop :=
  ∃ (p : PeriodicTotal CK →ₗ[Rhat]
    (FloerCountData.cochainQuiver (R := Rhat) (universalGeometry G D).degree).hom () ())
    (hp : p ∘ₗ dK = dq ∘ₗ p),
    Function.Bijective (homologyMap p hdK ((CT).differential_sq () ()) hp) ∧
    ∀ a : QuantumCell (Dart E), rawCO (Finsupp.single a 1) =
    homologyMap p hdK ((CT).differential_sq () ()) hp
      (koszulIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q) (Finsupp.single a 1))

/-- The actual completed graph count is bijective from the quasi-isomorphic Koszul
model and its basis count comparison, allowing extra acyclic chord generators. -/
theorem completedGraphCOZero_bijective_of_Koszul_comparison
    (h : UniversalTorusComparison G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Function.Bijective rawCO := by
  obtain ⟨p, hp, hqi, hsame⟩ := h
  exact countedMap_bijective_of_Koszul_comparison qK (criticalRoots q) (criticalRoots_sq q)
    dq ((CT).differential_sq () ()) p hp hqi rawCO hsame

/-- This is the residual universal-torus nonvanishing target on the actual category. -/
theorem universalTorusSelfNonzero_of_Koszul_comparison
    (h : UniversalTorusComparison G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Nontrivial ((CT).HomCohomology () ()) :=
  (completedGraphCOZero_bijective_of_Koszul_comparison G q βV βE D pole fT hT hbT
    PT fCOT hCOTpar hCOTbdy h).injective.nontrivial

variable
  (fS : PositiveRigidFiniteness (sourceGeometry G D))
  (hS : V3.CountParity (sourceGeometry G D) fS)
  (hbS : WeightedBoundary (sourceGeometry G D) fS (sourceCharacter G q βV βE))
  (P : DiscChoices (sourceGeometry G D))
  (fCO : IncidenceFinite (sourceGeometry G D) P (quantumIncidence pole))
  (hCOpar : CO.CountParity (sourceGeometry G D) P (quantumIncidence pole) fCO
    (sourceCharacter G q βV βE))
  (hCObdy : ClosedOpenBoundary (sourceGeometry G D) P (quantumIncidence pole) fCO
    (sourceCharacter G q βV βE) (sourceCategory G q βV βE D fS hS hbS) .torus)

local notation "actualCO" =>
  graphClosedOpen G q βV βE D fS hS hbS pole P fCO hCOpar hCObdy

/-- Smith's source transfer and identification of its two maps on every incidence cell
prove injectivity of the actual counted restricted graph CO. The source assertion is
assumed once; its filtered proof ingredients are not additional premises. -/
theorem graphClosedOpen_injective_of_source_smithC
    (hTorus : UniversalTorusComparison G q βV βE D pole fT hT hbT
      PT fCOT hCOTpar hCOTbdy)
    {QS BS HS : Type} [AddCommGroup QS] [Module K QS]
    [AddCommGroup BS] [Module K BS] [AddCommGroup HS] [Module K HS]
    (sourceCompleted : QS →ₗ[K] BS) (sourceCO : QS →ₗ[K] HS)
    (hTheoremC : SmithCTransfer sourceCompleted sourceCO)
    (quantum : (QuantumCell (Dart E) →₀ K) ≃ₗ[K] QS)
    (left : (CT).HomCohomology () () →ₗ[K] BS)
    (right : (restrictedComplex (sourceGeometry G D)
      (sourceCategory G q βV βE D fS hS hbS) .torus).homology 0 →ₗ[K] HS)
    (hLeft : Function.Injective left)
    (hCompleted : ∀ a, left (rawCO (Finsupp.single a 1)) =
      sourceCompleted (quantum (Finsupp.single a 1)))
    (hCO : ∀ a, right (actualCO (Finsupp.single a 1)) =
      sourceCO (quantum (Finsupp.single a 1))) : Function.Injective actualCO :=
  injective_of_source_smithC sourceCompleted sourceCO hTheoremC rawCO actualCO
    quantum left right hLeft hCompleted hCO
    (completedGraphCOZero_bijective_of_Koszul_comparison G q βV βE D pole fT hT hbT
      PT fCOT hCOTpar hCOTbdy hTorus).injective

/-- The minimal square form on the two actual graph counts. Smith C is used to
identify `theta` with its completed quasi-isomorphism; the square itself is checked
only on fixed incidence cells. No injectivity of the right-hand comparison is needed. -/
theorem graphClosedOpen_injective_of_smith_square
    (hTorus : UniversalTorusComparison G q βV βE D pole fT hT hbT
      PT fCOT hCOTpar hCOTbdy)
    {Z : Type} [AddCommGroup Z] [Module K Z]
    (theta : (CT).HomCohomology () () →ₗ[K] Z)
    (phi : (restrictedComplex (sourceGeometry G D)
      (sourceCategory G q βV βE D fS hS hbS) .torus).homology 0 →ₗ[K] Z)
    (hTheta : Function.Injective theta)
    (hsame : ∀ a, theta (rawCO (Finsupp.single a 1)) =
      phi (actualCO (Finsupp.single a 1))) : Function.Injective actualCO :=
  CO.injective_of_smithCTransfer rawCO actualCO
    (smithCTransfer_of_basis_square rawCO actualCO theta phi hTheta hsame)
    (completedGraphCOZero_bijective_of_Koszul_comparison G q βV βE D pole fT hT hbT
      PT fCOT hCOTpar hCOTbdy hTorus).injective

end JainFirst.PaperFaithful.CO2
