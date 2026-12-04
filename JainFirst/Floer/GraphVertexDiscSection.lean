module

public import JainFirst.Floer.GraphConstantRoundSection
public import JainFirst.Floer.GraphDiscRegroupSectionGeometry
public import JainFirst.Floer.GraphVertexDiscTube
public import JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.GraphConstantRoundSection
import all JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphVertexDiscTube
import all JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.Pairwise.GraphVertexNativeEnergy

/-!
# Nonlinear CR sections on every original graph-vertex disc branch

The active round trine and every inactive actual trine factor are
constructed separately, assembled on the original raw-jet completion,
and returned to the literal dart manifold. The final theorem retains
each original native Maslov-two class, quotient point and marked point.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The existing off-shell trine construction supplies its same tube,
boundary support and genuine nonlinear physical CR section. -/
theorem exists_graphActiveTrineDiscSection (hq : 2 < q) (i : Fin 3) (a : TrineLevel) :
    Nonempty (GraphDiscSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (fun z ↦ (triangleClassMarkedSection i a).map.val z) triangle) := by
  let g := trineEvaluationRotation i a
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i g
  refine ⟨{
    U := d.U, core := d.core, map := d.map, frame := d.frame,
    residual := roundTrineDiscAmbientResidual hq i d.e,
    open_U := d.open_U, zero_core := d.zero_core, core_subset := d.core_subset,
    core_dense := d.core_dense, map_zero := ?_, tube := d.tube,
    boundary := fun x hx w ↦ (d.frame_tangent x hx w).choose,
    core_smooth := d.core_smooth, residual_smooth := d.residual_smooth,
    residual_zero := d.residual_zero, residual_physical := d.residual_physical
  }⟩
  rw [d.map_zero]
  exact funext fun z ↦ (triangleRotatedReference_apply i g z).symm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ triangleModel)
local notation "Iₛ" => sphereProductModel (Dart E)

/-- Every original graph-vertex representative has its actual smooth
nonlinear CR residual on the original completed raw-jet source. -/
theorem exists_graphVertexDiscSection (hq : 2 < q) (v : V) (i : Fin 3)
    (p : G.vertexConstraint) :
    Nonempty (GraphDiscSection (p := (q : ℝ≥0∞)) (graphVertexDiscPlanes G φ v i p)
      (potentialProductStructure (Dart E))
      (fun z ↦ (graphVertexClassMarkedSection G φ v i p p).map.val z) G.vertexConstraint) := by
  let : Nonempty V := ⟨v⟩
  let a := vertexEvaluationPoint G φ p v
  let b : ℂ → TrineProduct := fun z ↦ (triangleClassMarkedSection i a).map.val z
  let P := graphVertexDiscFactorPlanes G φ v i p
  let c : ℂ → V → TrineProduct := fun z w ↦
    if w = v then b z else (vertexEvaluationPoint G φ p w).val
  have hex (w : V) : Nonempty (GraphDiscSection (p := (q : ℝ≥0∞)) (P w)
      triangleProductStructure (fun z ↦ c z w) triangle) := by
    by_cases hw : w = v
    · subst w
      have hP : P v = roundTrineAmbientPlanes i := by
        dsimp only [P, graphVertexDiscFactorPlanes]
        exact ite_eq_left rfl
      rw [hP]
      simpa only [c, ite_true] using exists_graphActiveTrineDiscSection hq i a
    · have hP : P w = graphConstantTrinePlanes (vertexEvaluationPoint G φ p w) := by
        dsimp only [P, graphVertexDiscFactorPlanes]
        exact ite_eq_right hw
      rw [hP]
      simpa only [c, ite_eq_right hw] using
        exists_graphConstantTrineDiscSection hq (vertexEvaluationPoint G φ p w)
  let d := fun w ↦ Classical.choice (hex w)
  obtain ⟨d₀⟩ := exists_graphDiscPiSection P (fun _ ↦ triangleProductStructure)
    (graphVertexGroupedStructure G φ) (graphVertexGroupedStructure_apply G φ)
    (fun w z ↦ c z w) (fun _ ↦ triangle) d
  let R := graphVertexRegroupLinear G φ
  let Ψ := graphVertexRegroupDiffeomorph G φ
  have h := exists_graphDiscRegroupSection R Ψ (graphDiscPiPlanes P)
    (potentialProductStructure (Dart E)) (graphVertexGroupedStructure G φ)
    (fun y w ↦ SmoothAlmostComplexStructure.mfderiv_pullback_apply Ψ.symm
      (potentialProductStructure (Dart E)) y w)
    c (Set.pi Set.univ (fun _ : V ↦ triangle)) d₀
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
  exact h

/-- Every point of the original native Maslov-two evaluation fibre
receives the constructed whole nonlinear section, retaining its exact
full class and marked quotient representative with source mark one. -/
theorem exists_graphVertexNativeFibreSection [DecidableEq E] (hq : 2 < q)
    (p : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (JainFirst.Pairwise.mixedStageDiscMaslov G φ none) p) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscSection (p := (q : ℝ≥0∞)) planes (potentialProductStructure (Dart E))
          u.map.val.toFun G.vertexConstraint) := by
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
    graphVertexDiscPlanes G φ v i p, exists_graphVertexDiscSection G φ hq v i p⟩

end JainFirst.NativeInterface.V2
