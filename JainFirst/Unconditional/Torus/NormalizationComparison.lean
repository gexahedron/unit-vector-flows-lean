module

public import JainFirst.PaperFaithful.CO2.GraphComparison
import all JainFirst.PaperFaithful.CO2.GraphComparison
import all JainFirst.PaperFaithful.CO2.CountComparison
import all JainFirst.PaperFaithful.CO2.DivisorNormalization
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.Torus
import all JainFirst.CliffordTotalCompletion

/-!
# C06/C35: the homotopy-level torus normalization

`CO.UniversalTorusNormalization` (C06/C35) asks for a linear equivalence of chain
modules between the completed Koszul model and the actual counted universal-torus
self complex. `CO2.UniversalTorusComparison` asks only for a chain map from the same
fixed Koszul model into the same literal complex which is bijective on homology, and
for the same-map identification of the actual completed count on every incidence cell.

This file proves that the old linear normalization implies the homotopy-level one, so
replacing the premise loses no consumer. The two endpoint consequences, bijectivity
of `CO.completedGraphCOZero` and nonvanishing of the universal torus self cohomology,
are then restated from the revised premise with exactly the endpoint's conclusions.
Nothing here constructs a chain map or a count: these are interface theorems.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.EquatorJacobian
open JainFirst.CliffordClosedOpen JainFirst.PaperFaithful JainFirst.PaperFaithful.CO
open scoped BigOperators Classical

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance normalizationComparisonUniversalGenerators :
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
local notation "dq" => (CT).m.differential () ()
local notation "qK" => (fun i ↦ (q i : K))
local notation "rawCO" =>
  completedGraphCOZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy

local instance normalizationComparisonGroundModule (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)

local instance normalizationComparisonGroundTower (N : ModuleCat Rhat) :
    IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- C35 under the old linear model: the witnesses of `CO.UniversalTorusNormalization`
identify the actual completed count on each incidence cell with the homology map of the
model applied to the canonical Koszul incidence class. -/
theorem rawCO_single_eq_of_normalization
    (present : SphereQuantumPresentation qK ≃ₗ[K] (QuantumCell (Dart E) →₀ K))
    (model : PeriodicTotal (completedTorusComplex (criticalRoots q)
      (koszulComplex (Dart E) qK)) ≃ₗ[Rhat]
        (FloerCountData.cochainQuiver (R := Rhat) (universalGeometry G D).degree).hom () ())
    (hmodel : model.toLinearMap ∘ₗ periodicTotalDifferential
      (completedTorusComplex (criticalRoots q) (koszulComplex (Dart E) qK)) =
        dq ∘ₗ model.toLinearMap)
    (COAlg : SphereQuantumPresentation qK →ₐ[K] CompletedJacobian (criticalRoots q) qK)
    (hpresent : ∀ a : QuantumCell (Dart E),
      present (∏ i ∈ a, pointClass qK i) = Finsupp.single a 1)
    (halg : ∀ a, (koszulTarget qK (criticalRoots q) (criticalRoots_sq q) dq
      ((CT).differential_sq () ()) model hmodel).symm (rawCO (present a)) = COAlg a)
    (hdiv : ∀ i, COAlg (pointClass qK i) =
      Ideal.Quotient.mk _ (algebraMap (Laurent (Dart E) K) Rhat
        (laurentCoordinate (K := K) i : Laurent (Dart E) K)))
    (a : QuantumCell (Dart E)) :
    rawCO (Finsupp.single a 1) =
      homologyMap model.toLinearMap (periodicTotalDifferential_sq _)
        ((CT).differential_sq () ()) hmodel
        (CO2.koszulIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q)
          (Finsupp.single a 1)) := by
  have hAlg : COAlg =
      (completedQuantumJacobianEquiv (criticalRoots q) (criticalRoots_sq q)).toAlgHom := by
    apply quantumPresentation_algHom_ext
    intro i
    exact (hdiv i).trans
      (completedQuantumJacobianEquiv_pointClass (criticalRoots q) (criticalRoots_sq q) i).symm
  have h1 := halg (∏ i ∈ a, pointClass qK i)
  rw [hpresent a, hAlg] at h1
  have h2 : CO2.completedIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q)
      (Finsupp.single a 1) = completedQuantumJacobianEquiv (criticalRoots q) (criticalRoots_sq q)
        (∏ i ∈ a, pointClass qK i) := by
    change completedQuantumJacobianEquiv (criticalRoots q) (criticalRoots_sq q)
      ((CO2.quantumPresentation qK).symm (Finsupp.single a 1)) = _
    rw [(LinearEquiv.symm_apply_eq _).mpr (CO2.quantumPresentation_prod qK a).symm]
  have h3 : CO2.koszulIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q)
      (Finsupp.single a 1) =
      (completedTotalIdentification (criticalRoots q) (koszulComplex (Dart E) qK)
        (koszulComplexHomologyZeroEquiv
          (nonzeroWeights_of_roots (criticalRoots q) (criticalRoots_sq q)))
        (subsingleton_koszulComplex_homology_one
          (nonzeroWeights_of_roots (criticalRoots q) (criticalRoots_sq q)))).symm
        (completedQuantumJacobianEquiv (criticalRoots q) (criticalRoots_sq q)
          (∏ i ∈ a, pointClass qK i)) := by
    rw [← h2]
    rfl
  rw [(LinearEquiv.symm_apply_eq _).mp h1, h3]
  simp only [koszulTarget, transportedCompletedTarget, LinearEquiv.trans_apply]
  rfl

/-- C06/C35: the old linear chain-model normalization implies the homotopy-level
comparison with the same fixed Koszul model, on the same literal complex and the same
actual completed count. The comparison map is the old model itself. -/
theorem universalTorusComparison_of_normalization
    (h : CO.UniversalTorusNormalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    CO2.UniversalTorusComparison G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy := by
  obtain ⟨present, model, hmodel, COAlg, hpresent, halg, hdiv⟩ := h
  exact ⟨model.toLinearMap, hmodel,
    (model.homologyEquiv (periodicTotalDifferential_sq _) ((CT).differential_sq () ())
      hmodel).bijective,
    rawCO_single_eq_of_normalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
      present model hmodel COAlg hpresent halg hdiv⟩

/-- Endpoint conclusion 1 from the homotopy-level premise: the actual completed
closed--open count is bijective (the endpoint consumes only its injectivity). -/
theorem completedGraphCOZero_bijective_of_comparison
    (h : CO2.UniversalTorusComparison G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Function.Bijective rawCO :=
  CO2.completedGraphCOZero_bijective_of_Koszul_comparison G q βV βE D pole fT hT hbT
    PT fCOT hCOTpar hCOTbdy h

/-- Endpoint conclusion 2 from the homotopy-level premise: universal torus self
nonvanishing on the actual category. -/
theorem universalTorusSelfNonzero_of_comparison
    (h : CO2.UniversalTorusComparison G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Nontrivial ((CT).HomCohomology () ()) :=
  CO2.universalTorusSelfNonzero_of_Koszul_comparison G q βV βE D pole fT hT hbT
    PT fCOT hCOTpar hCOTbdy h

/-- The endpoint's nonvanishing input already follows from injectivity of the actual
count, because the incidence source is nonzero. -/
theorem universalTorusSelfNonzero_of_injective (h : Function.Injective rawCO) :
    Nontrivial ((CT).HomCohomology () ()) :=
  h.nontrivial

end JainFirst.Unconditional.Torus
