module

public import JainFirst.Unconditional.Torus.NormalizationComparison
import all JainFirst.Unconditional.Torus.NormalizationComparison
import all JainFirst.PaperFaithful.CO2.GraphComparison
import all JainFirst.PaperFaithful.CO2.CountComparison
import all JainFirst.PaperFaithful.CO.GraphTorus

/-!
# C06/C35: the consumer-minimal torus premise

The final ordinary-pearl endpoint uses the universal torus normalization only through
injectivity of the actual completed closed--open count `CO.completedGraphCOZero` and
nonvanishing of the universal torus self cohomology. The premise below asks for exactly
what gives both:

* a chain map `r` from the literal actual universal-torus self chain module to the fixed
  completed Koszul model, and
* the same-map incidence identification (C35): on each quantum incidence cell, the map
  induced by `r` sends the actual completed count to the canonical Koszul incidence class.

No chain-module equivalence and no rank condition on the selected chords is required, so
an added acyclic chord pair is harmless. The old linear normalization implies this premise,
and so does any homotopy-level comparison together with a one-sided homotopy inverse.
The premise is a statement about the actual count; nothing here constructs `r`.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.EquatorJacobian
open JainFirst.CliffordClosedOpen JainFirst.PaperFaithful JainFirst.PaperFaithful.CO
open scoped BigOperators

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

section ProdChains

variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The direct sum of two square-zero endomorphisms is square zero. -/
theorem prodMap_comp_self_eq_zero {d : Module.End R M} {e : Module.End R N}
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) : d.prodMap e ∘ₗ d.prodMap e = 0 := by
  rw [LinearMap.prodMap_comp, hd, he, LinearMap.prodMap_zero]

/-- The summand inclusion is a chain map. -/
theorem inl_chain (d : Module.End R M) (e : Module.End R N) :
    LinearMap.inl R M N ∘ₗ d = d.prodMap e ∘ₗ LinearMap.inl R M N :=
  LinearMap.ext fun x ↦ by simp

/-- A chain map out of a summand extends by zero on the complementary summand. -/
theorem fst_chain (d : Module.End R M) (e : Module.End R N) (dP : Module.End R P)
    (r : M →ₗ[R] P) (hr : r ∘ₗ d = dP ∘ₗ r) :
    (r ∘ₗ LinearMap.fst R M N) ∘ₗ d.prodMap e = dP ∘ₗ (r ∘ₗ LinearMap.fst R M N) :=
  LinearMap.ext fun x ↦ by simpa using LinearMap.congr_fun hr x.1

end ProdChains

section Abstract

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
  (q : ι → k) (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)

local notation "CK" => completedTorusComplex roots (koszulComplex ι q)
local notation "dK" => periodicTotalDifferential CK
local notation "hdK" => periodicTotalDifferential_sq CK

local instance retractionGroundModule (N : ModuleCat (Completion roots)) : Module k N :=
  Module.compHom N (algebraMap k (Completion roots))

local instance retractionGroundTower (N : ModuleCat (Completion roots)) :
    IsScalarTower k (Completion roots) N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {M : Type} [AddCommGroup M] [Module (Completion roots) M]
  [Module k M] [IsScalarTower k (Completion roots) M]
  (d : Module.End (Completion roots) M) (hd : d ∘ₗ d = 0)

/-- A chain retraction to the Koszul model which carries a counted map to the canonical
incidence classes on every cell carries it there everywhere. -/
theorem countedMap_comp_eq_of_Koszul_retraction
    (r : M →ₗ[Completion roots] PeriodicTotal CK) (hr : r ∘ₗ d = dK ∘ₗ r)
    (counted : (Finset ι →₀ k) →ₗ[k] d.homology hd)
    (hsame : ∀ a, homologyMap r hd hdK hr (counted (Finsupp.single a 1)) =
      CO2.koszulIncidenceEquiv q roots hroot (Finsupp.single a 1)) :
    (homologyMap r hd hdK hr).restrictScalars k ∘ₗ counted =
      (CO2.koszulIncidenceEquiv q roots hroot).toLinearMap := by
  apply Finsupp.basisSingleOne.ext
  exact hsame

/-- The counted map is injective under such a retraction. No quasi-isomorphism, chain
equivalence or rank condition on `M` is used. -/
theorem countedMap_injective_of_Koszul_retraction
    (r : M →ₗ[Completion roots] PeriodicTotal CK) (hr : r ∘ₗ d = dK ∘ₗ r)
    (counted : (Finset ι →₀ k) →ₗ[k] d.homology hd)
    (hsame : ∀ a, homologyMap r hd hdK hr (counted (Finsupp.single a 1)) =
      CO2.koszulIncidenceEquiv q roots hroot (Finsupp.single a 1)) :
    Function.Injective counted := by
  have hcomp : Function.Injective
      ((homologyMap r hd hdK hr).restrictScalars k ∘ₗ counted) := by
    rw [countedMap_comp_eq_of_Koszul_retraction q roots hroot d hd r hr counted hsame]
    exact (CO2.koszulIncidenceEquiv q roots hroot).injective
  exact Function.Injective.of_comp
    (show Function.Injective (⇑((homologyMap r hd hdK hr).restrictScalars k) ∘ ⇑counted)
      from hcomp)

/-- Negative control: the zero chain map never satisfies the incidence identification,
because the canonical class of the empty cell is nonzero. -/
theorem not_Koszul_retraction_zero
    (counted : (Finset ι →₀ k) →ₗ[k] d.homology hd)
    (hr : (0 : M →ₗ[Completion roots] PeriodicTotal CK) ∘ₗ d = dK ∘ₗ 0) :
    ¬ ∀ a, homologyMap (0 : M →ₗ[Completion roots] PeriodicTotal CK) hd hdK hr
        (counted (Finsupp.single a 1)) =
      CO2.koszulIncidenceEquiv q roots hroot (Finsupp.single a 1) := by
  intro h
  have h0 := h ∅
  rw [show homologyMap (0 : M →ₗ[Completion roots] PeriodicTotal CK) hd hdK hr = 0 from
    homologyMap_zero d dK hd hdK, LinearMap.zero_apply] at h0
  exact (Finsupp.single_ne_zero.mpr one_ne_zero)
    ((CO2.koszulIncidenceEquiv q roots hroot).map_eq_zero_iff.mp h0.symm)

/-- Positive control on the model itself: the identity of the Koszul model satisfies the
incidence identification for the canonical incidence map. -/
theorem Koszul_retraction_id (a : Finset ι) :
    homologyMap (LinearMap.id : PeriodicTotal CK →ₗ[Completion roots] PeriodicTotal CK)
        hdK hdK (by simp) (CO2.koszulIncidenceEquiv q roots hroot (Finsupp.single a 1)) =
      CO2.koszulIncidenceEquiv q roots hroot (Finsupp.single a 1) := by
  rw [homologyMap_id]
  rfl

omit [Module k M] [IsScalarTower k (Completion roots) M] in
/-- Robustness: retraction data survive an added direct summand of the chain module, in
particular an acyclic chord pair. The counted map is followed by the summand inclusion. -/
theorem Koszul_retraction_prod {N : Type} [AddCommGroup N] [Module (Completion roots) N]
    (e : Module.End (Completion roots) N) (he : e ∘ₗ e = 0)
    (r : M →ₗ[Completion roots] PeriodicTotal CK) (hr : r ∘ₗ d = dK ∘ₗ r)
    (x : d.homology hd) :
    homologyMap (r ∘ₗ LinearMap.fst (Completion roots) M N)
        (prodMap_comp_self_eq_zero hd he) hdK (fst_chain d e dK r hr)
        (homologyMap (LinearMap.inl (Completion roots) M N) hd
          (prodMap_comp_self_eq_zero hd he) (inl_chain d e) x) =
      homologyMap r hd hdK hr x := by
  rw [homologyMap_homologyMap]
  rfl

end Abstract

section Graph

open scoped Classical

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance koszulRetractionUniversalGenerators :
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
local notation "CK" => completedTorusComplex (criticalRoots q) (koszulComplex (Dart E) qK)
local notation "dK" => periodicTotalDifferential CK
local notation "hdK" => periodicTotalDifferential_sq CK
local notation "Chains" =>
  (FloerCountData.cochainQuiver (R := Rhat) (universalGeometry G D).degree).hom () ()

local instance koszulRetractionGroundModule (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)

local instance koszulRetractionGroundTower (N : ModuleCat Rhat) : IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- C06/C35, consumer-minimal form. A chain map from the literal actual universal-torus
self chain module to the fixed completed Koszul model whose induced map sends the actual
completed count of every quantum incidence cell to its canonical Koszul incidence class. -/
@[expose] def UniversalTorusKoszulRetraction : Prop :=
  ∃ (r : Chains →ₗ[Rhat] PeriodicTotal CK) (hr : r ∘ₗ dq = dK ∘ₗ r),
    ∀ a : QuantumCell (Dart E),
      homologyMap r ((CT).differential_sq () ()) hdK hr (rawCO (Finsupp.single a 1)) =
        CO2.koszulIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q) (Finsupp.single a 1)

/-- Endpoint conclusion 1: the actual completed closed--open count is injective. This is
the only property of the count used by the ordinary-pearl endpoint. -/
theorem completedGraphCOZero_injective_of_koszulRetraction
    (h : UniversalTorusKoszulRetraction G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Function.Injective rawCO := by
  obtain ⟨r, hr, hsame⟩ := h
  exact countedMap_injective_of_Koszul_retraction qK (criticalRoots q) (criticalRoots_sq q)
    dq ((CT).differential_sq () ()) r hr rawCO hsame

/-- Endpoint conclusion 2: universal torus self nonvanishing on the actual category. -/
theorem universalTorusSelfNonzero_of_koszulRetraction
    (h : UniversalTorusKoszulRetraction G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Nontrivial ((CT).HomCohomology () ()) :=
  (completedGraphCOZero_injective_of_koszulRetraction G q βV βE D pole fT hT hbT PT fCOT
    hCOTpar hCOTbdy h).nontrivial

/-- The old linear C06/C35 normalization implies the consumer-minimal premise, with the
inverse of the old model as retraction. -/
theorem koszulRetraction_of_normalization
    (h : CO.UniversalTorusNormalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    UniversalTorusKoszulRetraction G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy := by
  obtain ⟨present, model, hmodel, COAlg, hpresent, halg, hdiv⟩ := h
  have hr : model.symm.toLinearMap ∘ₗ dq = dK ∘ₗ model.symm.toLinearMap := by
    refine LinearMap.ext fun x ↦ model.injective ?_
    have hx := LinearMap.congr_fun hmodel (model.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hx ⊢
    exact hx.symm
  refine ⟨model.symm.toLinearMap, hr, fun a ↦ ?_⟩
  rw [rawCO_single_eq_of_normalization G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
    present model hmodel COAlg hpresent halg hdiv a, homologyMap_homologyMap]
  have hid : model.symm.toLinearMap ∘ₗ model.toLinearMap =
      (LinearMap.id : PeriodicTotal CK →ₗ[Rhat] PeriodicTotal CK) :=
    LinearMap.ext fun x ↦ model.symm_apply_apply x
  simp only [hid, homologyMap_id]
  rfl

/-- A forward homotopy-level comparison (C06 in `CO2.UniversalTorusComparison` form, without
its quasi-isomorphism clause) and a reverse chain map that is a left homotopy inverse give
the consumer-minimal premise. -/
theorem koszulRetraction_of_comparison_of_homotopy
    (p : PeriodicTotal CK →ₗ[Rhat] Chains) (hp : p ∘ₗ dK = dq ∘ₗ p)
    (hsame : ∀ a : QuantumCell (Dart E), rawCO (Finsupp.single a 1) =
      homologyMap p hdK ((CT).differential_sq () ()) hp
        (CO2.koszulIncidenceEquiv qK (criticalRoots q) (criticalRoots_sq q)
          (Finsupp.single a 1)))
    (r : Chains →ₗ[Rhat] PeriodicTotal CK) (hr : r ∘ₗ dq = dK ∘ₗ r)
    (k : PeriodicTotal CK →ₗ[Rhat] PeriodicTotal CK)
    (hrp : r ∘ₗ p - LinearMap.id = dK ∘ₗ k + k ∘ₗ dK) :
    UniversalTorusKoszulRetraction G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy := by
  refine ⟨r, hr, fun a ↦ ?_⟩
  rw [hsame a, homologyMap_homologyMap,
    homologyMap_eq_of_sub_eq (r ∘ₗ p) LinearMap.id k hdK hdK _ (by simp) hrp, homologyMap_id]
  rfl

end Graph

end JainFirst.Unconditional.Torus
