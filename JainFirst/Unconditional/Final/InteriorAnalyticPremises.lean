module

public import JainFirst.PaperFaithful.ReducedConstruction
public import JainFirst.Unconditional.Polygon.AnalyticPullback
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.Unconditional.Polygon.AnalyticPullback
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData

/-!
# Analytic premises at interior representatives

`PolygonDomain` puts the output puncture at the smallest angle in `[0, 2π)`. A configuration
with output angle `0` sits on the boundary of the angle coordinates, and
`JainFirst.Unconditional.Polygon.not_realizes_fredholm_of_cut` shows that the V4 realization
clause cannot be met there with a Fredholm derivative once an end-fixed rotation family of
solutions exists, which is the case for the selected block geometry at every stable arity.
`V4.AnalyticRealization` and `V4.Regularity` quantify over such representatives.

This file states the same analytic content at *interior* representatives, those with
`0 < angle 0`, together with the purely geometric statement that every positive orbit has
such a representative:

* `HasInteriorRepresentatives D`;
* `InteriorAnalyticRealization D A`: `Realizes` and Fredholm at every interior positive
  configuration;
* `InteriorRegularity D A`: at every interior representative of an isolated orbit, also
  surjectivity and index `3`;
* `InteriorIndexGrading D A`: the index parity formula at every interior configuration.

`InteriorAnalyticPremises G D` is `AnalyticPremises G D` with the three V4 fields replaced by
these four, on `D` and its two literal pullbacks; the coherence, the four product boundary
structures and the disjoint-pair Hamiltonian convention are unchanged.

Proved here:
* the old premise implies the new one given the geometric coverage of `D`
  (`interiorAnalyticPremises_of_analyticPremises`): it is a weakening up to coverage;
* the pullback fields follow from those of `D` (`interiorAnalyticPremises_of_ambient`);
* count parity follows from one interior representative per isolated orbit
  (`countParity_of_interiorAnalyticFields`), which is the only use of the analytic fields
  downstream.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators Classical ContDiff Manifold Topology

namespace JainFirst.Unconditional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Geometry

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)

/-- Every positive orbit has a representative whose output angle lies strictly inside the
coordinate sector. This is a property of the geometry alone. -/
def HasInteriorRepresentatives : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (q : D.Moduli X x z),
    ∃ u : D.Configurations X x z, Quotient.mk _ u = q ∧ 0 < u.val.1.angle 0

/-- Realization and Fredholmness at every interior positive configuration. -/
def InteriorAnalyticRealization (A : V4.AnalyticData D) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    0 < u.val.1.angle 0 →
      V4.OperatorChart.Realizes D (A (n + 1) X x z u).chart u ∧
        (A (n + 1) X x z u).linearization.IsFredholm

/-- Regularity of quotient index zero at every interior representative of an isolated
positive orbit, in the same chart family. -/
def InteriorRegularity (A : V4.AnalyticData D) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (q : D.Moduli X x z),
    IsOpen ({q} : Set (D.Moduli X x z)) →
    ∀ u : D.Configurations X x z, Quotient.mk _ u = q → 0 < u.val.1.angle 0 →
      V4.OperatorChart.Realizes D (A (n + 1) X x z u).chart u ∧
        (A (n + 1) X x z u).linearization.IsFredholm ∧
        Surjective (A (n + 1) X x z u).linearization ∧
        (A (n + 1) X x z u).linearization.index = 3

/-- The index parity formula of `V4.IndexGrading`, at every interior configuration. -/
def InteriorIndexGrading (A : V4.AnalyticData D) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    0 < u.val.1.angle 0 →
      ((((A (n + 1) X x z u).linearization.index - 3 : ℤ) : ZMod 2) =
        (∑ j, D.degree (X j.castSucc) (X j.succ) (x j)) -
          D.degree (X 0) (X (Fin.last (n + 1))) z + 2 - (n + 1 : ℕ))

/-- The four interior analytic fields for one geometry and one chart family. -/
def InteriorAnalyticFields (A : V4.AnalyticData D) : Prop :=
  HasInteriorRepresentatives D ∧ InteriorAnalyticRealization D A ∧
    InteriorRegularity D A ∧ InteriorIndexGrading D A

/-- The V4 fields restrict to interior representatives; only the geometric coverage is
added. -/
theorem interiorAnalyticFields_of_v4 (A : V4.AnalyticData D)
    (hcov : HasInteriorRepresentatives D) (hreal : V4.AnalyticRealization D A)
    (hreg : V4.Regularity D A) (hindex : V4.IndexGrading D A) :
    InteriorAnalyticFields D A :=
  ⟨hcov, fun n X x z u _ ↦ hreal n X x z u, fun n X x z q hq u hu _ ↦ hreg n X x z q hq u hu,
    fun n X x z u _ ↦ hindex n X x z u⟩

/-- **Count parity from one interior representative per isolated orbit.** This replaces
`PaperFaithful.countParity_of_regular_index`, the only consumer of the analytic fields. -/
theorem countParity_of_interiorAnalyticFields (fR : PositiveRigidFiniteness D)
    (A : V4.AnalyticData D) (h : InteriorAnalyticFields D A) : CountParity D fR := by
  obtain ⟨hcov, -, hreg, hindex⟩ := h
  intro n X x z hz
  cases n with
  | zero => exact (hz rfl).elim
  | succ n =>
    let := fR n X x z
    have hne : Nonempty (D.Rigid X x z) := by
      by_contra hn
      let : IsEmpty (D.Rigid X x z) := ⟨fun u ↦ hn ⟨u⟩⟩
      exact hz (by simp [positiveClassCounts, modTwoClassCount])
    obtain ⟨q, hq⟩ := hne
    obtain ⟨u, hu, hpos⟩ := hcov n X x z q
    have hind := hindex n X x z u hpos
    have hzero := (hreg n X x z q hq u hu hpos).2.2.2
    rw [hzero] at hind
    have he : (0 : ZMod 2) =
        (∑ j, D.degree (X j.castSucc) (X j.succ) (x j)) -
          D.degree (X 0) (X (Fin.last (n + 1))) z + 2 - (n + 1 : ℕ) := by
      simpa using hind
    push_cast at he ⊢
    linear_combination he

/-! ### Literal pullbacks -/

variable (j : P → O)

open Floer.V4.AlgebraFunctor Polygon

private theorem pullbackModuli_mk' {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
    (z : D.Generators (j (X 0)) (j (X (Fin.last n))))
    (u : (V2.pullbackGeometry D j).Configurations X x z) :
    pullbackModuliHomeomorph D j X x z (Quotient.mk _ u) =
      Quotient.mk _ (pullbackConfigurationsHomeomorph D j X x z u) := rfl

private theorem pullbackConfigurations_angle {n : ℕ} (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
    (z : D.Generators (j (X 0)) (j (X (Fin.last n))))
    (u : (V2.pullbackGeometry D j).Configurations X x z) :
    (pullbackConfigurationsHomeomorph D j X x z u).val.1 = u.val.1 := rfl

/-- Coverage by interior representatives passes to literal pullbacks. -/
theorem hasInteriorRepresentatives_pullback (h : HasInteriorRepresentatives D) :
    HasInteriorRepresentatives (V2.pullbackGeometry D j) := by
  intro n X x z q
  obtain ⟨v, hv, hpos⟩ := h n (j ∘ X) x z (pullbackModuliHomeomorph D j X x z q)
  let e := pullbackConfigurationsHomeomorph D j X x z
  refine ⟨e.symm v, ?_, ?_⟩
  · apply (pullbackModuliHomeomorph D j X x z).injective
    rw [pullbackModuli_mk', Homeomorph.apply_symm_apply]
    exact hv
  · have h' := pullbackConfigurations_angle D j X x z (e.symm v)
    rw [Homeomorph.apply_symm_apply] at h'
    rw [← h']
    exact hpos

/-- The interior fields of `D` give those of every literal pullback, for the identical
transported chart family. -/
theorem interiorAnalyticFields_pullback (A : V4.AnalyticData D)
    (h : InteriorAnalyticFields D A) :
    InteriorAnalyticFields (V2.pullbackGeometry D j) (analyticDataPullback D j A) := by
  obtain ⟨hcov, hreal, hreg, hindex⟩ := h
  refine ⟨hasInteriorRepresentatives_pullback D j hcov, ?_, ?_, ?_⟩
  · intro n X x z u hpos
    obtain ⟨hR, hF⟩ := hreal n (j ∘ X) x z (pullbackConfigurationsHomeomorph D j X x z u) hpos
    exact ⟨(realizes_pullback_iff D j X x z _ u).2 hR, hF⟩
  · intro n X x z q hq u hu hpos
    have hq' : IsOpen ({pullbackModuliHomeomorph D j X x z q} :
        Set (D.Moduli (j ∘ X) x z)) := by
      rw [← image_singleton, (pullbackModuliHomeomorph D j X x z).isOpen_image]
      exact hq
    have hmk : Quotient.mk _ (pullbackConfigurationsHomeomorph D j X x z u) =
        pullbackModuliHomeomorph D j X x z q := by
      rw [← hu]
      exact (pullbackModuli_mk' D j X x z u).symm
    obtain ⟨hR, hF, hS, hI⟩ := hreg n (j ∘ X) x z _ hq' _ hmk hpos
    exact ⟨(realizes_pullback_iff D j X x z _ u).2 hR, hF, hS, hI⟩
  · intro n X x z u hpos
    exact hindex n (j ∘ X) x z (pullbackConfigurationsHomeomorph D j X x z u) hpos

end Geometry

/-! ### The graph premise -/

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- `AnalyticPremises` with the three V4 analytic fields replaced by the four interior
fields, on `D` and its literal source and universal-torus pullbacks. Every other clause is
the clause of `AnalyticPremises`, unchanged. -/
def InteriorAnalyticPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop :=
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  ∃ (A : V4.AnalyticData D) (AS : V4.AnalyticData S) (AT : V4.AnalyticData T),
    V4.PerturbationCoherence D ∧
    InteriorAnalyticFields D A ∧ InteriorAnalyticFields S AS ∧ InteriorAnalyticFields T AT ∧
    V4.BoundaryStructureAt D (some .vertex) (V4.potentialProductStructure (Dart E)) ∧
    V4.BoundaryStructureAt D (some .edge) (V4.potentialProductStructure (Dart E)) ∧
    V4.BoundaryStructureAt D (some .torus) (V4.potentialProductStructure (Dart E)) ∧
    V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)) ∧
    V4.DisjointPairHamiltonian G D

omit [Fintype V] in
/-- **Reduction to the selected geometry.** The pullback fields are not independent work:
the interior fields of `D`, its coherence, the four product boundary structures and the
disjoint-pair convention give the whole premise. -/
theorem interiorAnalyticPremises_of_ambient
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (A : V4.AnalyticData D) (hcoh : V4.PerturbationCoherence D)
    (hA : InteriorAnalyticFields D A)
    (hJV : V4.BoundaryStructureAt D (some .vertex) (V4.potentialProductStructure (Dart E)))
    (hJE : V4.BoundaryStructureAt D (some .edge) (V4.potentialProductStructure (Dart E)))
    (hJT : V4.BoundaryStructureAt D (some .torus) (V4.potentialProductStructure (Dart E)))
    (hJU : V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)))
    (hzero : V4.DisjointPairHamiltonian G D) : InteriorAnalyticPremises G D :=
  ⟨A, Polygon.analyticDataPullback D _ A, Polygon.analyticDataPullback D _ A, hcoh, hA,
    interiorAnalyticFields_pullback D _ A hA, interiorAnalyticFields_pullback D _ A hA,
    hJV, hJE, hJT, hJU, hzero⟩

omit [Fintype V] in
/-- **Weakening up to coverage.** The existing premise implies the new one as soon as the
geometry has interior representatives; coverage of the two pullbacks follows from that
of `D`. -/
theorem interiorAnalyticPremises_of_analyticPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hA : PaperFaithful.AnalyticPremises G D) (hcov : HasInteriorRepresentatives D) :
    InteriorAnalyticPremises G D := by
  obtain ⟨A, AS, AT, hcoh, hreal, hreg, hindex, hrealS, hregS, hindexS, hrealT, hregT,
    hindexT, hJV, hJE, hJT, hJU, hzero⟩ := hA
  exact ⟨A, AS, AT, hcoh, interiorAnalyticFields_of_v4 D A hcov hreal hreg hindex,
    interiorAnalyticFields_of_v4 _ AS (hasInteriorRepresentatives_pullback D _ hcov)
      hrealS hregS hindexS,
    interiorAnalyticFields_of_v4 _ AT (hasInteriorRepresentatives_pullback D _ hcov)
      hrealT hregT hindexT,
    hJV, hJE, hJT, hJU, hzero⟩

end Graph

end JainFirst.Unconditional
