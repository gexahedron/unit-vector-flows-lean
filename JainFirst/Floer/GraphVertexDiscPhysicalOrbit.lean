module

public import JainFirst.Floer.GraphActiveDiscPhysicalOrbit
public import JainFirst.Floer.GraphConstantRoundRegularity
public import JainFirst.Floer.GraphDiscPhysicalOrbitActiveFactor
public import JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
public import JainFirst.Floer.GraphVertexDiscSection
import all JainFirst.Floer.GraphVertexDiscSection
import all JainFirst.Floer.GraphVertexDiscTube
import all JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Pairwise.GraphVertexNativeEnergy

/-!
# Physical marked-source orbit jets on every original graph-vertex branch

One actual full native section is constructed for every original
Maslov-two evaluation-fibre point. Its true full derivative is onto and
Fredholm of index three times the number of vertices plus two. The
selected representative retains the original full class, quotient and
boundary marked point. The active trine supplies its two actual conformal
source directions to that same whole nonlinear section; the normalized
operator is onto with index three times the vertex count.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ triangleModel)
local notation "Iₛ" => sphereProductModel (Dart E)

/-- Every original graph-vertex representative has its genuine full
nonlinear section and onto Fredholm derivative on the original completion. -/
theorem exists_graphVertexDiscPhysicalSlicedSection (hq : 2 < q) (v : V) (i : Fin 3)
    (p : G.vertexConstraint) :
    Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (graphVertexDiscPlanes G φ v i p)
      (potentialProductStructure (Dart E))
      (fun z ↦ (graphVertexClassMarkedSection G φ v i p p).map.val z) G.vertexConstraint (3 * (Fintype.card V : ℤ) + 2)) := by
  let : Nonempty V := ⟨v⟩
  let a := vertexEvaluationPoint G φ p v
  let b : ℂ → TrineProduct := fun z ↦ (triangleClassMarkedSection i a).map.val z
  let P := graphVertexDiscFactorPlanes G φ v i p
  let c : ℂ → V → TrineProduct := fun z w ↦
    if w = v then b z else (vertexEvaluationPoint G φ p w).val
  have hex (w : V) : Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) (P w)
      triangleProductStructure (fun z ↦ c z w) triangle (if w = v then 5 else 3)) := by
    by_cases hw : w = v
    · subst w
      have hP : P v = roundTrineAmbientPlanes i := by
        dsimp only [P, graphVertexDiscFactorPlanes]
        exact ite_eq_left rfl
      rw [hP]
      simpa only [c, ite_true] using exists_graphActiveTrineDiscRegularSection hq i a
    · have hP : P w = graphConstantTrinePlanes (vertexEvaluationPoint G φ p w) := by
        dsimp only [P, graphVertexDiscFactorPlanes]
        exact ite_eq_right hw
      rw [hP]
      simpa only [c, ite_eq_right hw] using
        exists_graphConstantTrineDiscRegularSection hq (vertexEvaluationPoint G φ p w)
  have ha : Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (P v)
      triangleProductStructure (fun z ↦ c z v) triangle (if v = v then 5 else 3)) := by
    have hP : P v = roundTrineAmbientPlanes i := by
      dsimp only [P, graphVertexDiscFactorPlanes]
      exact ite_eq_left rfl
    rw [hP]
    simpa only [c, ite_true] using exists_graphActiveTrinePhysicalSlicedSection hq i a
  have hconstant : ∀ w, w ≠ v → ∃ y : TrineProduct, (fun z ↦ c z w) = fun _ ↦ y := by
    intro w hw
    refine ⟨(vertexEvaluationPoint G φ p w).val, ?_⟩
    funext z
    exact ite_eq_right hw
  obtain ⟨d₀⟩ := exists_graphDiscPiPhysicalSlicedSection_of_active P (fun _ ↦ triangleProductStructure)
    (graphVertexGroupedStructure G φ) (graphVertexGroupedStructure_apply G φ)
    (fun w z ↦ c z w) (fun _ ↦ triangle) (fun w ↦ if w = v then 5 else 3) v hex hconstant ha
  let R := graphVertexRegroupLinear G φ
  let Ψ := graphVertexRegroupDiffeomorph G φ
  have h := graphDiscRegroupPhysicalSlicedSection R Ψ (graphDiscPiPlanes P)
    (potentialProductStructure (Dart E)) (graphVertexGroupedStructure G φ)
    (fun y w ↦ SmoothAlmostComplexStructure.mfderiv_pullback_apply Ψ.symm
      (potentialProductStructure (Dart E)) y w)
    c (Set.pi Set.univ (fun _ : V ↦ triangle))
    (∑ w : V, if w = v then 5 else 3) d₀
  have hc : Ψ.symm ∘ c =
      (fun z ↦ (graphVertexClassMarkedSection G φ v i p p).map.val z) := by
    funext z
    apply Ψ.injective
    change Ψ (Ψ.symm (c z)) = Ψ ((graphVertexClassMarkedSection G φ v i p p).map.val z)
    rw [Ψ.apply_symm_apply, graphVertexClassMarkedSection_map, graphVertexRegroup_originalInsertion]
    funext w
    change (if w = v then b z else (vertexEvaluationPoint G φ p w).val) =
      Function.update (fun t ↦ (vertexEvaluationPoint G φ p t).val) v (b z) w
    by_cases hw : w = v
    · subst w
      rw [Function.update_self]
      exact ite_eq_left rfl
    · rw [Function.update_of_ne hw]
      exact ite_eq_right hw
  have hs : Ψ ⁻¹' Set.pi Set.univ (fun _ : V ↦ triangle) = G.vertexConstraint := by
    ext x
    rw [G.mem_vertexConstraint_iff_trine φ]
    constructor
    · intro hx w
      have ht := (trineMomentCoordinates_eq_zero_iff_mem_trine _).1 (hx w (Set.mem_univ w))
      convert ht using 1
      funext j
      fin_cases j <;> rfl
    · intro hx w hw
      apply (trineMomentCoordinates_eq_zero_iff_mem_trine _).2
      convert hx w using 1
      funext j
      fin_cases j <;> rfl
  rw [hc, hs] at h
  have hk (w : V) : (if w = v then (5 : ℤ) else 3) =
      3 + (if w = v then 2 else 0) := by
    split_ifs <;> norm_num
  have hsum : (∑ w : V, if w = v then (5 : ℤ) else 3) =
      3 * (Fintype.card V : ℤ) + 2 := by
    simp_rw [hk]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', mul_comm]
  rw [hsum] at h
  exact ⟨h⟩

/-- Every point of the original native Maslov-two evaluation fibre
receives the constructed whole regular section, retaining its exact
full class and marked quotient representative with source mark one. -/
theorem exists_graphVertexNativeFibrePhysicalSlicedSection [DecidableEq E] (hq : 2 < q)
    (p : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (JainFirst.Pairwise.mixedStageDiscMaslov G φ none) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) planes (potentialProductStructure (Dart E))
          u.map.val.toFun G.vertexConstraint (3 * (Fintype.card V : ℤ) + 2)) := by
  rcases a with ⟨⟨B, hμ⟩, ⟨a, ha⟩⟩
  obtain ⟨v, i, rfl⟩ :=
    (JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoClass_has_disc_iff
      G φ B hμ p).1 ⟨a⟩
  let u := graphVertexClassMarkedSection G φ v i p p
  have hquot : (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p)) = a := by
    apply (graphVertexClassEvaluationHomeomorph G φ v i p).injective
    rw [graphVertexClassEvaluationHomeomorph_apply, graphVertexClassEvaluationHomeomorph_apply]
    change u.map.val.eval (u.mark 0) = DiscModuli.eval 0 a
    exact (graphVertexClassMarkedSection_eval G φ v i p p).trans ha.symm
  exact ⟨u, hquot, Subtype.ext (graphVertexClassMarkedSection_mark G φ v i p p),
    graphVertexDiscPlanes G φ v i p, exists_graphVertexDiscPhysicalSlicedSection G φ hq v i p⟩

end JainFirst.NativeInterface.V2
