module

public import JainFirst.Unconditional.Polygon.Orbit.PolygonTransport
public import JainFirst.Unconditional.Polygon.Orbit.SelectedStableLaw
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
public import JainFirst.Floer.PolygonNativeFilling
public import JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Normalized representatives of the selected geometry (package 1(a))

Every orbit of stable arity of `selectedGeometry G φ a` has a representative configuration on a
NORMALIZED domain: move a representative on `d` to `stableNormalizedDomain hn d` by the inverse
of `stableNormalizer hn d` (`Orbit.polygonTransport`), using

* the positive-arity equivariance of the selected perturbation one-forms and target structures
  (`selectedGeometry_perturbationCoherence`, component `PositiveAutEquivariance`);
* the exact equivariance of the descended end charts
  (`descendStablePolygonData_endChart_equivariant`; the seed layer keeps the end charts,
  `blockSeedFamilyFloerGeometry_chart`);
* `stableNormalizer_image_side`, `stableNormalizer_inv_puncture`;

then fill the transported polygon on the explicit expansion (`Polygon.exists_filled`) and identify
its moduli point (identity class by `FloerGeometry.classInvariant`).

Main results: `selectedGeometry_normalizedRepresentatives a :
NormalizedRepresentatives (selectedGeometry G φ a)` (unconditional), and `stableOrbitLaw_selected`
(the stable law from the two remaining inputs).
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-- **Exact equivariance of the selected end charts** at stable arities. -/
theorem selectedGeometry_endChart_equivariant (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Label) (d e : PolygonDomain n) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (n + 1)) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    f.toFun ((((selectedGeometry G φ a).polygonData n X d).endChart i).toFun q) =
      (((selectedGeometry G φ a).polygonData n X e).endChart i).toFun q := by
  rw [selectedGeometry_eq]
  unfold blockSeedParameterGeometry
  rw [blockSeedFamilyFloerGeometry_chart, blockSeedFamilyFloerGeometry_chart,
    blockFloerGeometry_stable _ _ _ _ hn, blockFloerGeometry_stable _ _ _ _ hn]
  exact descendStablePolygonData_endChart_equivariant hn _ d e f hf i hq

/-- The positive-arity equivariance of the selected geometry. -/
theorem selectedGeometry_positiveAutEquivariance (a : Λ) :
    Floer.V2.PositiveAutEquivariance (selectedGeometry G φ a) :=
  (selectedGeometry_perturbationCoherence G φ a).1.2.2

/-- **Normalization of one configuration of stable arity.** -/
theorem exists_normalized_configuration (a : Λ) (m : ℕ) (X : Fin (m + 3) → Label)
    (x : ∀ i : Fin (m + 2), (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last (m + 2))))
    (v : (selectedGeometry G φ a).Configurations X x z) :
    ∃ (d₀ : NormalizedDomain (m + 2)) (v' : (selectedGeometry G φ a).Configurations X x z),
      v'.val.1 = d₀.val ∧
        moduliPoint (selectedGeometry G φ a) X x z v' = moduliPoint (selectedGeometry G φ a) X x z v := by
  have hn : 2 ≤ m + 2 := by omega
  set d := v.val.1 with hd
  set g := stableNormalizer hn d with hg
  set e := stableNormalizedDomain hn d with he
  let h := g.symm
  have hp : ∀ i, h.toFun (e.val.puncture i) = d.puncture i :=
    fun i ↦ stableNormalizer_inv_puncture hn d i
  have hside : ∀ i, MapsTo h.toFun (e.val.side i) (d.side i) := by
    intro i y hy
    rw [← stableNormalizer_image_side hn d i] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    change g.invFun (g.toFun w) ∈ d.side i
    rw [g.inverse.1 (d.side_subset_surface i hw).1]
    exact hw
  have heq := selectedGeometry_positiveAutEquivariance G φ a (m + 1) X e.val d h hp
  have hH : ∀ w ∈ openDisc, ∀ y v, ((selectedGeometry G φ a).polygonData (m + 2) X d).hamiltonianForm (h.toFun w) y
      (fderiv ℝ h.toFun w v) = ((selectedGeometry G φ a).polygonData (m + 2) X e.val).hamiltonianForm w y v := by
    intro w hw y v
    rw [PolygonData.hamiltonianForm_apply, PolygonData.hamiltonianForm_apply]
    exact (heq w hw y).1 v
  have hJ : ∀ w ∈ openDisc, ∀ y,
      (((selectedGeometry G φ a).polygonData (m + 2) X d).complexStructure (h.toFun w)).toEndomorphism y =
        (((selectedGeometry G φ a).polygonData (m + 2) X e.val).complexStructure w).toEndomorphism y :=
    fun w hw y ↦ (heq w hw y).2
  have hend : ∀ i (q : ℝ × ℝ), q ∈ endHalfStrip (decide (i = 0)) →
      h.toFun ((((selectedGeometry G φ a).polygonData (m + 2) X e.val).endChart i).toFun q) =
        (((selectedGeometry G φ a).polygonData (m + 2) X d).endChart i).toFun q :=
    fun i q hq ↦ selectedGeometry_endChart_equivariant G φ a hn X e.val d h hp i hq
  let sol := polygonTransport v.val.2.solution h hp hside hH hJ hend
  obtain ⟨F, hF⟩ := Polygon.exists_filled ((selectedGeometry G φ a).expand (m + 2) X e.val) sol
    (fun i ↦ isClosed_decoratedLabels G _)
  let v' : (selectedGeometry G φ a).Configurations X x z := ⟨⟨e.val, F⟩, fun h1 ↦ absurd h1 (by omega)⟩
  refine ⟨e, v', rfl, ?_⟩
  have hrel : (polygonReparametrization ((selectedGeometry G φ a).polygonData (m + 2) X)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)).r
      ((selectedGeometry G φ a).forgetExpansion X x z v') ((selectedGeometry G φ a).forgetExpansion X x z v) := by
    refine ⟨h, hp, fun w _ ↦ ?_⟩
    change F.solution.toFun w = v.val.2.solution.toFun (h.toFun w)
    rw [hF, polygonTransport_toFun]
    rfl
  rw [Lift.moduliPoint_eq_iff]
  exact ⟨hrel, (selectedGeometry G φ a).classInvariant (m + 2) X x z _ _ hrel⟩

/-- **Package 1(a): normalized representatives of the selected geometry.** Every orbit of stable
arity (in particular every isolated one) has a representative configuration on a normalized
domain. -/
theorem selectedGeometry_normalizedRepresentatives (a : Λ) :
    NormalizedRepresentatives (selectedGeometry G φ a) := by
  intro m X x z q _
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  obtain ⟨d₀, v', hv', hq⟩ := exists_normalized_configuration G φ a m X x z v
  exact ⟨d₀, v', hv', hq⟩

/-- **The stable orbit law of the selected geometry, normalization discharged.** Intermediate: the
two remaining inputs are the zero input `SelectedZeroRegular G φ a` (agent "gate2-fredholm": C2, C3,
generic `a`) and the expanded-disc comparison `ExpansionTransportCloseAt` (package 1(b), domain
half). -/
theorem stableOrbitLaw_selected (a : Λ) (hC : SelectedZeroRegular G φ a)
    (hE : ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters →
        ExpansionTransportCloseAt hn d₀ p₀) :
    Chart.StableOrbitLaw (selectedGeometry G φ a) :=
  stableOrbitLaw_of_selectedZeroRegular G φ a (selectedGeometry_normalizedRepresentatives G φ a)
    hC hE

end JainFirst.Unconditional.Polygon.Orbit
