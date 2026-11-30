module

public import JainFirst.Floer.V4.Regularity
public import JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.GeometricCounts

/-!
# Literal pullbacks of the V4 analytic fields

`AnalyticPremises` asks for analytic charts, realization, regularity and index grading
on the selected geometry `D` and, separately, on the two literal pullbacks
`V2.pullbackGeometry D some` and `V2.pullbackGeometry D (fun _ ↦ none)`.

A pullback has no independent perturbation data: its polygon data, end paths,
residual and degrees are those of `D` at the composed labels. This file transports a
chart family of `D` to every literal pullback, along the existing configuration and
moduli homeomorphisms, and proves that the three V4 fields transfer. The charts are
the identical Banach spaces, coordinate maps and nonlinear sections; nothing is
re-chosen. Consequently the `S` and `T` fields of `AnalyticPremises` are not
independent analytic work once the `D` fields are proved.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Unconditional.Polygon

open Floer Floer.V4 Floer.V4.AlgebraFunctor

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  (j : P → O)

/-- Side labels commute with relabelling. -/
theorem sideLabels_comp_pullback {n : ℕ} (X : Fin (n + 1) → P) :
    FloerGeometry.sideLabels (j ∘ X) = j ∘ FloerGeometry.sideLabels X := by
  funext i
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> rfl

/-- Reuse the identical chart of the ambient geometry. The structure fields of an
operator chart do not depend on the geometry or labels. -/
@[expose] def pullbackBanachChart {n : ℕ} {X : Fin (n + 1) → P}
    (B : BanachOperatorChart D (j ∘ X)) :
    BanachOperatorChart (V2.pullbackGeometry D j) X where
  source := B.source
  target := B.target
  chart :=
    { domain := B.chart.domain
      map := B.chart.map
      smoothParameters := B.chart.smoothParameters
      nonlinear := B.chart.nonlinear
      observe := B.chart.observe
      frame := B.chart.frame }

/-- The chart family of a literal pullback: at a pullback configuration use the
ambient chart at the corresponding ambient configuration. -/
@[expose] def analyticDataPullback (A : AnalyticData D) : AnalyticData (V2.pullbackGeometry D j) :=
  fun n X x z u ↦ pullbackBanachChart D j (A n (j ∘ X) x z (pullbackConfigurationsHomeomorph D j X x z u))

variable {n : ℕ} (X : Fin (n + 1) → P)
  (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
  (z : D.Generators (j (X 0)) (j (X (Fin.last n))))

/-- Admissibility of an off-shell map is the same condition before and after relabelling. -/
theorem admissibleMap_pullback_iff (d : PolygonDomain n) (f : ℂ → M) :
    AdmissibleMap (V2.pullbackGeometry D j) X x z d f ↔ AdmissibleMap D (j ∘ X) x z d f := by
  have hside : ∀ i, (L ∘ j) (FloerGeometry.sideLabels X i) =
      L (FloerGeometry.sideLabels (j ∘ X) i) := fun i ↦ by
    rw [sideLabels_comp_pullback]
    rfl
  unfold AdmissibleMap
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, fun i ↦ (hside i) ▸ h₂ i, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, fun i ↦ (hside i).symm ▸ h₂ i, h₃⟩

private theorem pullbackConfigurations_domain
    (u : (V2.pullbackGeometry D j).Configurations X x z) :
    (pullbackConfigurationsHomeomorph D j X x z u).val.1 = u.val.1 := rfl

private theorem pullbackConfigurations_solution
    (u : (V2.pullbackGeometry D j).Configurations X x z) :
    (pullbackConfigurationsHomeomorph D j X x z u).val.2.solution.toFun =
      u.val.2.solution.toFun := rfl

/-- Realization transfers: the residual, admissibility, centre and family-lifting clauses
are the same statements about the same chart. -/
theorem realizes_pullback_iff (B : BanachOperatorChart D (j ∘ X))
    (u : (V2.pullbackGeometry D j).Configurations X x z) :
    OperatorChart.Realizes (V2.pullbackGeometry D j) (pullbackBanachChart D j B).chart u ↔
      OperatorChart.Realizes D B.chart (pullbackConfigurationsHomeomorph D j X x z u) := by
  unfold OperatorChart.Realizes
  simp only [admissibleMap_pullback_iff]
  exact Iff.rfl

/-- The moduli homeomorphism sends the class of a configuration to the class of its image. -/
private theorem pullbackModuli_mk (u : (V2.pullbackGeometry D j).Configurations X x z) :
    pullbackModuliHomeomorph D j X x z (Quotient.mk _ u) =
      Quotient.mk _ (pullbackConfigurationsHomeomorph D j X x z u) := rfl

omit X x z in
/-- Realization and Fredholmness of every positive problem transfer to the literal pullback,
with the identical charts. -/
theorem analyticRealization_pullback (A : AnalyticData D) (h : AnalyticRealization D A) :
    AnalyticRealization (V2.pullbackGeometry D j) (analyticDataPullback D j A) := by
  intro n X x z u
  obtain ⟨hR, hF⟩ := h n (j ∘ X) x z (pullbackConfigurationsHomeomorph D j X x z u)
  exact ⟨(realizes_pullback_iff D j X x z _ u).2 hR, hF⟩

omit X x z in
/-- Regularity at every isolated orbit transfers along the moduli homeomorphism, at every
representative of that orbit. -/
theorem regularity_pullback (A : AnalyticData D) (h : Regularity D A) :
    Regularity (V2.pullbackGeometry D j) (analyticDataPullback D j A) := by
  intro n X x z q hq
  have hq' : IsOpen ({pullbackModuliHomeomorph D j X x z q} : Set (D.Moduli (j ∘ X) x z)) := by
    rw [← image_singleton, (pullbackModuliHomeomorph D j X x z).isOpen_image]
    exact hq
  intro u hu
  have hmk : Quotient.mk _ (pullbackConfigurationsHomeomorph D j X x z u) =
      pullbackModuliHomeomorph D j X x z q := by
    rw [← hu]
    exact (pullbackModuli_mk D j X x z u).symm
  obtain ⟨hR, hF, hS, hI⟩ := h n (j ∘ X) x z _ hq' _ hmk
  exact ⟨(realizes_pullback_iff D j X x z _ u).2 hR, hF, hS, hI⟩

omit X x z in
/-- The index grading uses the identical operators and the restricted degrees. -/
theorem indexGrading_pullback (A : AnalyticData D) (h : IndexGrading D A) :
    IndexGrading (V2.pullbackGeometry D j) (analyticDataPullback D j A) := by
  intro n X x z u
  exact h n (j ∘ X) x z (pullbackConfigurationsHomeomorph D j X x z u)

omit X x z in
/-- The three V4 analytic fields on a literal pullback follow from the same fields on `D`. -/
theorem analyticFields_pullback (A : AnalyticData D)
    (h : AnalyticRealization D A ∧ Regularity D A ∧ IndexGrading D A) :
    AnalyticRealization (V2.pullbackGeometry D j) (analyticDataPullback D j A) ∧
      Regularity (V2.pullbackGeometry D j) (analyticDataPullback D j A) ∧
      IndexGrading (V2.pullbackGeometry D j) (analyticDataPullback D j A) :=
  ⟨analyticRealization_pullback D j A h.1, regularity_pullback D j A h.2.1,
    indexGrading_pullback D j A h.2.2⟩

end JainFirst.Unconditional.Polygon
