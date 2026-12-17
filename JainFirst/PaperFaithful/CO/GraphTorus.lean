module

public import JainFirst.PaperFaithful.CO.GraphMaps
public import JainFirst.PaperFaithful.CO.Torus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.Floer.V2.Perturbations

/-!
# The residual universal-torus self-nonvanishing field

AD08 (adaptation): instantiate the Koszul/divisor normalization theorem on the actual
completed marked count of the literal universal pullback of `D`. The root equations
and all weights are fixed by `Coefficients`. The result is precisely the ring-torus
self-nonvanishing conclusion in `ResidualGraphPremises`; it is not an assumed field.

Open inputs are the quantum-source presentation, a chain equivalence from the completed
Koszul complex to the actual count differential, and multiplicativity/divisor normalization
of the transported actual count. These statements are about the displayed maps.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.EquatorJacobian
open JainFirst.CliffordClosedOpen
open scoped BigOperators Classical

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance graphTorusUniversalGenerators :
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

local instance graphTorusGroundModule
    (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)
local instance graphTorusGroundTower (N : ModuleCat Rhat) : IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- AD08, adaptation: the precise model and normalization obligation on the ACTUAL
completed graph count. It contains neither CO injectivity nor self-nonvanishing. -/
def UniversalTorusNormalization : Prop :=
  ∃ (present : SphereQuantumPresentation qK ≃ₗ[K] (QuantumCell (Dart E) →₀ K))
    (model : PeriodicTotal (completedTorusComplex (criticalRoots q)
      (koszulComplex (Dart E) qK)) ≃ₗ[Rhat]
        (FloerCountData.cochainQuiver (R := Rhat) (universalGeometry G D).degree).hom () ())
    (hmodel : model.toLinearMap ∘ₗ periodicTotalDifferential
      (completedTorusComplex (criticalRoots q) (koszulComplex (Dart E) qK)) =
        dq ∘ₗ model.toLinearMap)
    (COAlg : SphereQuantumPresentation qK →ₐ[K] CompletedJacobian (criticalRoots q) qK),
    (∀ a : QuantumCell (Dart E),
      present (∏ i ∈ a, pointClass qK i) = Finsupp.single a 1) ∧
    (∀ a, (koszulTarget qK (criticalRoots q) (criticalRoots_sq q) dq
      ((CT).differential_sq () ()) model hmodel).symm (rawCO (present a)) = COAlg a) ∧
    ∀ i, COAlg (pointClass qK i) =
      Ideal.Quotient.mk _ (algebraMap (Laurent (Dart E) K) Rhat
        (laurentCoordinate (K := K) i : Laurent (Dart E) K))

/-- AD08, adaptation: normalization proves bijectivity of the ACTUAL ground-source
completed CO count, without assuming bijectivity of any geometric map. -/
theorem completedGraphCOZero_bijective_of_Koszul_normalization
    (h : UniversalTorusNormalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Function.Bijective rawCO := by
  classical
  obtain ⟨present, model, hmodel, COAlg, _hpresent, halg, hdiv⟩ := h
  let actualCO := rawCO ∘ₗ present.toLinearMap
  have hbij : Function.Bijective actualCO :=
    torusCO_bijective_of_divisor_normalization qK (criticalRoots q) (criticalRoots_sq q)
      dq ((CT).differential_sq () ()) model hmodel actualCO COAlg halg hdiv
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := present.surjective a
    obtain ⟨b', rfl⟩ := present.surjective b
    exact congrArg present (hbij.injective hab)
  · intro y
    obtain ⟨a, ha⟩ := hbij.surjective y
    exact ⟨present a, ha⟩

/-- AD08, adaptation: the residual self-nonvanishing field follows from the ACTUAL
completed count normalization. Nontriviality of the quantum incidence source is automatic. -/
theorem universalTorusSelfNonzero_of_Koszul_normalization
    (h : UniversalTorusNormalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Nontrivial ((CT).HomCohomology () ()) :=
  (completedGraphCOZero_bijective_of_Koszul_normalization G q βV βE D pole fT hT hbT
    PT fCOT hCOTpar hCOTbdy h).injective.nontrivial

end JainFirst.PaperFaithful.CO
