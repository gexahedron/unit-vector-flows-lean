module

public import JainFirst.PaperFaithful.CO2.DivisorNormalization
public import JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO2.DivisorNormalization
import all JainFirst.PaperFaithful.CO2.QuantumBasis
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO.Torus
import all JainFirst.CliffordClosedOpenCompletion
import all JainFirst.Floer.V2.Perturbations

/-!
# Canonical algebra removes independent normalization witnesses

CO2 constructs the quantum incidence presentation and completed local algebra map.
On the old strict-chain-model branch of `UniversalTorusNormalization`, only the
actual chain comparison and its same-map equality on incidence cells remain open.
The presentation, algebra homomorphism, multiplicativity transport and divisor values
are then proved, rather than repeated as independent fields.

This retains the exact old normalization target. It does not claim that an arbitrary
chord datum admits this chain-module equivalence: additional acyclic chord pairs can
prevent that. CO2's more general quasi-isomorphic branch is a different interface.
The ordinary root in `RootAssembly` asks for lower acceptance only on its selected
construction witnesses, rather than every unrelated analytic chord datum.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.EquatorJacobian
open JainFirst.CliffordClosedOpen
open scoped BigOperators

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance : DecidableEq E := Classical.decEq _

local instance normalizationUniversalGenerators :
    ∀ X Y : Unit, Fintype ((CO.universalGeometry G D).Generators X Y) :=
  fun _ _ ↦ inferInstanceAs (Fintype (D.Generators none none))

variable (pole : Dart E → UnitSphere)
  (fT : PositiveRigidFiniteness (CO.universalGeometry G D))
  (hT : V3.CountParity (CO.universalGeometry G D) fT)
  (hbT : RingWeightedBoundary (CO.universalGeometry G D) fT (CO.universalWeight G q βV βE))
  (PT : CO.DiscChoices (CO.universalGeometry G D))
  (fCOT : CO.IncidenceFinite (CO.universalGeometry G D) PT (CO.quantumIncidence pole))
  (hCOTpar : CO.CountParity (CO.universalGeometry G D) PT (CO.quantumIncidence pole) fCOT
    (CO.universalWeight G q βV βE))
  (hCOTbdy : CO.ClosedOpenBoundary (CO.universalGeometry G D) PT (CO.quantumIncidence pole)
    fCOT (CO.universalWeight G q βV βE)
    (CO.universalCategory G q βV βE D fT hT hbT) ())

local notation "Rhat" => Completion (criticalRoots q)
local notation "CT" => CO.universalCategory G q βV βE D fT hT hbT
local notation "qK" => (fun i ↦ (q i : K))
local notation "CK" => completedTorusComplex (criticalRoots q) (koszulComplex (Dart E) qK)
set_option quotPrecheck false in
local notation "dq" => (CT).m.differential () ()
local notation "rawCO" =>
  CO.completedGraphCOZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy

local instance normalizationGroundModule (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)

local instance normalizationGroundTower (N : ModuleCat Rhat) : IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- AD08: canonical incidence coordinates and completed quantum/Jacobian algebra fill
all algebraic fields of the old normalization. The two substantive open inputs are
the displayed actual chain-model equivalence and the actual count comparison on each
incidence basis cell. Neither CO bijectivity nor self-nonvanishing is assumed. -/
theorem universalTorusNormalization_of_incidence_comparison
    (model : PeriodicTotal CK ≃ₗ[Rhat]
      (FloerCountData.cochainQuiver (R := Rhat) (CO.universalGeometry G D).degree).hom () ())
    (hmodel : model.toLinearMap ∘ₗ periodicTotalDifferential CK = dq ∘ₗ model.toLinearMap)
    (hsame : ∀ a : CO.QuantumCell (Dart E),
      (CO.koszulTarget qK (criticalRoots q) (criticalRoots_sq q) dq
        ((CT).differential_sq () ()) model hmodel).symm (rawCO (Finsupp.single a 1)) =
          CO2.completedIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q)
            (Finsupp.single a 1)) :
    CO.UniversalTorusNormalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy := by
  let modeled : (CO.QuantumCell (Dart E) →₀ K) →ₗ[K]
      CompletedJacobian (criticalRoots q) qK :=
    ((CO.koszulTarget qK (criticalRoots q) (criticalRoots_sq q) dq
      ((CT).differential_sq () ()) model hmodel).symm.restrictScalars K).toLinearMap ∘ₗ rawCO
  have heq : modeled =
      (CO2.completedIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q)).toLinearMap := by
    apply Finsupp.basisSingleOne.ext
    exact hsame
  refine ⟨CO2.quantumPresentation qK, model, hmodel,
    (completedQuantumJacobianEquiv (criticalRoots q) (criticalRoots_sq q)).toAlgHom,
    CO2.quantumPresentation_prod qK, ?_, ?_⟩
  · intro a
    change modeled (CO2.quantumPresentation qK a) = _
    rw [heq]
    simp only [CO2.completedIncidenceEquiv, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  · intro i
    exact completedQuantumJacobianEquiv_pointClass (criticalRoots q) (criticalRoots_sq q) i

end JainFirst.PaperFaithful
