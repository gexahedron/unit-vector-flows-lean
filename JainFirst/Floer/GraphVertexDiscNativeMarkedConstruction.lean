module

public import JainFirst.Floer.GraphVertexDiscNativeMarkedAssembly
public import JainFirst.Floer.GraphVertexDiscNativeMarkedActive
public import JainFirst.Floer.GraphConstantDiscMarkedRound
public import JainFirst.Floer.GraphVertexDiscTube
import all JainFirst.Floer.GraphVertexDiscNativeMarkedAssembly
import all JainFirst.Floer.GraphVertexDiscNativeMarkedActive
import all JainFirst.Floer.GraphConstantDiscMarkedRound
import all JainFirst.Floer.GraphConstantRoundFactors
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphVertexDiscTube
import all JainFirst.Floer.GraphVertexDiscNativeMarked
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-!
# Constructed native marked charts for every original graph-vertex branch

The active trine chart and every inactive trine zero chart are genuinely
constructed once. The same chosen factor sections feed the original
whole-graph tube, nonlinear residual, true full derivative, physical
source orbits, and native marked conformal quotient chart.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private theorem activeFactorPacket
    (P Q : ℂ → Submodule ℝ RoundTrineAmbientModel) (centre : ℂ → TrineProduct)
    (κ k : ℤ) (i : Fin 3) (u₀ : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (hP : P = Q) (hκ : κ = k) (hc : centre = u₀.map.val.toFun)
    (a : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) Q triangleProductStructure u₀ k) :
    ∃ d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) P triangleProductStructure centre triangle κ,
      ∃ N : GraphDiscSliceNormalization d.linearization,
        (∀ j : Fin 2, GraphDiscPhysicalOrbit P (d.map 0) (d.frame 0)
          (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j)) ∧
        ∃ α : OpenPartialHomeomorph {x : N.slice.ker // d.residual x.val = 0}
            (DiscModuli triangleProductStructure 1 (trineDiagonalBasis i)),
          α.source = {x | x.val.val ∈ d.U} ∧
          α ⟨0, d.residual_zero⟩ = Quotient.mk _ u₀ ∧
          ∀ x ∈ α.source,
            ∃ u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i),
              u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
              EqOn u.map.val.toFun (d.map x.val.val) closedDisc ∧ α x = Quotient.mk _ u := by
  subst P
  subst κ
  subst centre
  exact ⟨a.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection,
    a.normalization, a.physical_orbit, a.zeroChart, a.zeroChart_source,
    a.zeroChart_at_zero, a.zeroChart_physical⟩

private theorem constantFactorPacket
    (P : ℂ → Submodule ℝ RoundTrineAmbientModel) (centre : ℂ → TrineProduct)
    (κ : ℤ) (point : TrineLevel)
    (hP : P = graphConstantTrinePlanes point) (hκ : κ = 3)
    (hc : centre = fun _ ↦ point.val)
    (a : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞))
      (graphConstantTrinePlanes point 0) triangleProductStructure point.val triangle 3) :
    ∃ d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) P triangleProductStructure centre triangle κ,
      ∃ g : OpenPartialHomeomorph {x : RealCompactDiscW1p (p := (q : ℝ≥0∞)) P //
          d.residual x = 0} TrineLevel,
        g.source = {x | x.val ∈ d.U} ∧
        (g ⟨0, d.residual_zero⟩).val = point.val ∧
        ∀ x ∈ g.source, ∀ z ∈ closedDisc, d.map x.val z = (g x).val := by
  subst P
  subst κ
  subst centre
  exact ⟨a.toGraphDiscRegularSection, a.zeroChart, a.zeroChart_source,
    a.zeroChart_at_zero, a.zeroChart_physical⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual graph representative obtained from the selected active
trine reference and the original inactive trine points. -/
abbrev graphVertexNativeMarkedReference (v : V) (i : Fin 3) (p₀ : G.vertexConstraint) :=
  graphVertexNativeMarkedProduct G φ v i p₀
    (triangleClassMarkedSection i (vertexEvaluationPoint G φ p₀ v))
    (fun w ↦ vertexEvaluationPoint G φ p₀ w.val)

/-- Every original graph-vertex Maslov-two branch has its constructed
native marked chart on the same full physical regular section. -/
theorem exists_graphVertexDiscNativeMarkedSection (hq : 2 < q) (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint) :
    Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) (graphVertexDiscPlanes G φ v i p₀)
      (potentialProductStructure (Dart E)) (graphVertexNativeMarkedReference G φ v i p₀)
      (3 * (Fintype.card V : ℤ) + 2)) := by
  let P := graphVertexDiscFactorPlanes G φ v i p₀
  let κ : V → ℤ := fun w ↦ if w = v then 5 else 3
  let u₀ := triangleClassMarkedSection i (vertexEvaluationPoint G φ p₀ v)
  let Core (w : V) := GraphDiscRegularSection (p := (q : ℝ≥0∞)) (P w)
    triangleProductStructure
    (fun z ↦ if w = v then u₀.map.val z else (vertexEvaluationPoint G φ p₀ w).val)
    triangle (κ w)
  let Active (w : V) (d : Core w) : Prop :=
    ∃ N : GraphDiscSliceNormalization d.linearization,
      (∀ j : Fin 2, GraphDiscPhysicalOrbit (P w) (d.map 0) (d.frame 0)
        (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j)) ∧
      ∃ α : OpenPartialHomeomorph {x : N.slice.ker // d.residual x.val = 0}
          (DiscModuli triangleProductStructure 1 (trineDiagonalBasis i)),
        α.source = {x | x.val.val ∈ d.U} ∧
        α ⟨0, d.residual_zero⟩ = Quotient.mk _ u₀ ∧
        ∀ x ∈ α.source,
          ∃ u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i),
            u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
            EqOn u.map.val.toFun (d.map x.val.val) closedDisc ∧ α x = Quotient.mk _ u
  let Inactive (w : V) (d : Core w) : Prop :=
    ∃ g : OpenPartialHomeomorph {x : RealCompactDiscW1p (p := (q : ℝ≥0∞)) (P w) //
        d.residual x = 0} TrineLevel,
      g.source = {x | x.val ∈ d.U} ∧
      (g ⟨0, d.residual_zero⟩).val = (vertexEvaluationPoint G φ p₀ w).val ∧
      ∀ x ∈ g.source, ∀ z ∈ closedDisc, d.map x.val z = (g x).val
  have hex (w : V) : ∃ d : Core w, (w = v → Active w d) ∧ (w ≠ v → Inactive w d) := by
    by_cases hw : w = v
    · subst w
      obtain ⟨a⟩ := exists_graphActiveTrineNativeMarkedSection hq i (vertexEvaluationPoint G φ p₀ v)
      have hP : P v = roundTrineAmbientPlanes i := by
        simp only [P, graphVertexDiscFactorPlanes, ite_true]
      have hκ : κ v = 5 := by simp only [κ, ite_true]
      have hc : (fun z ↦ if v = v then u₀.map.val z else
          (vertexEvaluationPoint G φ p₀ v).val) = u₀.map.val.toFun := by simp only [ite_true]
      obtain ⟨d,hd⟩ := activeFactorPacket (P v) (roundTrineAmbientPlanes i) _ (κ v) 5 i u₀
        hP hκ hc a
      exact ⟨d, fun _ ↦ hd, fun h ↦ False.elim (h rfl)⟩
    · obtain ⟨a⟩ := exists_graphConstantTrineDiscMarkedSection hq (vertexEvaluationPoint G φ p₀ w)
      have hP : P w = graphConstantTrinePlanes (vertexEvaluationPoint G φ p₀ w) := by
        simp only [P, graphVertexDiscFactorPlanes, ite_eq_right hw]
      have hκ : κ w = 3 := by simp only [κ, ite_eq_right hw]
      have hc : (fun z ↦ if w = v then u₀.map.val z else
          (vertexEvaluationPoint G φ p₀ w).val) =
          (fun _ ↦ (vertexEvaluationPoint G φ p₀ w).val) := by simp only [ite_eq_right hw]
      obtain ⟨d,hd⟩ := constantFactorPacket (P w) _ (κ w)
        (vertexEvaluationPoint G φ p₀ w) hP hκ hc a
      exact ⟨d, fun h ↦ False.elim (hw h), fun _ ↦ hd⟩
  choose d hA hI using hex
  obtain ⟨N, hN, α, hαS, hα₀, hα⟩ := hA v rfl
  have hi (w : {w : V // w ≠ v}) := hI w.val w.property
  choose g hgS hg₀ hg using hi
  have h := graphVertexNativeMarkedSectionOfFactors G φ P v i p₀ u₀
    (Subtype.ext (triangleClassMarkedSection_mark i _)) κ d N hN α hαS hα₀ hα g hgS hg₀ hg
  have hk (w : V) : κ w = 3 + (if w = v then (2 : ℤ) else 0) := by
    simp only [κ]
    split_ifs <;> norm_num
  have hsum : (∑ w, κ w) = 3 * (Fintype.card V : ℤ) + 2 := by
    simp_rw [hk]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', mul_comm]
  simpa only [hsum, graphVertexDiscPlanes, P, graphVertexNativeMarkedReference, u₀] using h

end JainFirst.NativeInterface.V2
