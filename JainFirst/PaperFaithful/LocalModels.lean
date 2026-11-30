module

public import JainFirst.PaperFaithful.PearlSteps
import all JainFirst.Floer.LocalPearlReduction
import all JainFirst.LocalFloerCohomology
import all JainFirst.Floer.V2.TriangleSweep

/-!
# Explicit local models in place of assumed source nonvanishing

The model proposition records class-refined local pearl tables, their index and
classical-product identities, and comparisons of the actual source Hom complexes with
their finite tensor products. Nonvanishing is proved from those inputs. Construction
of native pearl/PSS moduli realizing these tables and comparisons remains open.

The graph specialization fixes each local weight from the original dart weights. The
local inverse-weight equation is proved from graph compatibility, rather than assumed.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A specified pearl/tensor model of the two actual source Hom complexes. No factor or
source cohomology nonvanishing statement is a conjunct of this proposition. -/
def LocalPearlModels
    {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
    {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ)
    (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0) (qE : Fin m → Kˣ) : Prop :=
  ∃ (βV : ∀ v, Lift trinePair (trineSphereBackground (qV v)))
    (countsV : Fin n → TrinePearlCounts)
    (hindexV : ∀ v, TrianglePearlIndex (countsV v))
    (hboundaryV : ∀ v, TrianglePearlBoundary (countsV v)) (p : triangle)
    (hcurvV : ∀ v, TrianglePearlCurvature (countsV v)
      (triangleEvaluationCount triangleProductStructure p))
    (a : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1) (_ha : a ≠ 0)
    (_hfirst : ∀ v, TrianglePearlFirstDifferential (countsV v) a
      (V2.triangleSweepClass triangleProductStructure p))
    (_hMorse : ∀ v, TriangleClassicalMorse (βV v) (countsV v))
    (basis : ∀ i : Fin 4, K ≃ₗ[K] SingularCohomologyOver K (TopCat.of TrineLevel) i.val)
    (_hCup : ∀ v, TriangleClassicalCup (βV v) (countsV v) basis)
    (βE : ∀ e, Lift antidiagonalPair (antidiagonalSphereBackground (qE e)))
    (countsE : Fin m → AntidiagonalPearlCounts)
    (hindexE : ∀ e, AntidiagonalPearlIndex (countsE e))
    (hboundaryE : ∀ e, AntidiagonalPearlBoundary (countsE e)),
    PeriodicComparison (C.homComplex .vertex .vertex)
      (tensorSelfComplex n (fun v ↦ trinePearlComplex (βV v) (hqV v) (countsV v)
        (hindexV v) (hboundaryV v) (triangleEvaluationCount triangleProductStructure p)
        (triangle_evaluationCounts_equal p) (hcurvV v))) ∧
    PeriodicComparison (C.homComplex .edge .edge)
      (tensorSelfComplex m (fun e ↦ antidiagonalPearlComplex (βE e) (countsE e)
        (hindexE e) (hboundaryE e)))

/-- The complete local algebra and Künneth deduction removes the source-nonvanishing
endpoint. All geometric model/comparison requirements remain explicit in the antecedent. -/
theorem sourceSelfNonzero_of_localPearlModels
    {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
    {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ)
    (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0) (qE : Fin m → Kˣ)
    (h : LocalPearlModels C qV hqV qE) : V4.SourceSelfNonzero C := by
  obtain ⟨βV, countsV, hindexV, hboundaryV, p, hcurvV, a, ha, hfirst, hMorse,
    basis, hCup, βE, countsE, hindexE, hboundaryE, hV, hE⟩ := h
  apply sourceSelfNonzero_of_periodicProducts C n m _ _ _ _ hV hE
  · intro v
    exact triangle_pearl_even_nonzero (βV v) (hqV v) (countsV v) (hindexV v)
      (hboundaryV v) p (hcurvV v) a ha (hfirst v) (hMorse v) basis (hCup v)
  · intro e
    exact (antidiagonalPearl_selfFloer (βE e) (countsE e) (hindexE e)
      (hboundaryE e)).2.2.2

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- Fix an incident-dart order using the actual cubicity equation. -/
def incidentEnumeration (hc : G.Cubic) (v : V) : Fin 3 ≃ G.Incident v :=
  (finCongr (hc v).symm).trans (Finite.equivFin (G.Incident v)).symm

/-- The local vertex weights are literally the original dart weights in this order. -/
abbrev vertexWeights (hc : G.Cubic) (q : Dart E → Kˣ)
    (v : Fin (Fintype.card V)) (i : Fin 3) : Kˣ :=
  q (incidentEnumeration G hc ((Fintype.equivFin V).symm v) i).val

/-- Graph-compatible inverse weights imply every required local inverse-weight equation. -/
theorem vertexWeights_inverse_sum (hc : G.Cubic) (q : Dart E → Kˣ)
    (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) (v : Fin (Fintype.card V)) :
    ∑ i, ((vertexWeights G hc q v i : K)⁻¹) = 0 := by
  let w := (Fintype.equivFin V).symm v
  let := Fintype.ofFinite (G.Incident w)
  exact (Fintype.sum_equiv (incidentEnumeration G hc w) _ _ (fun _ ↦ rfl)).trans (hq w)

/-- Graph specialization of the explicit local models, with no independent local weights
and with exactly one factor per vertex and per edge. -/
def GraphLocalPearlModels
    (hc : G.Cubic) (q : Dart E → Kˣ)
    (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
    {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q) : Prop :=
  LocalPearlModels C (vertexWeights G hc q) (vertexWeights_inverse_sum G hc q hq)
    (fun e : Fin (Fintype.card E) ↦ q ((Fintype.equivFin E).symm e, false))

/-- The actual graph source self-groups are nonzero from the specified local pearl models. -/
theorem sourceSelfNonzero_of_graphLocalPearlModels
    (hc : G.Cubic) (q : Dart E → Kˣ)
    (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
    {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
    (h : GraphLocalPearlModels G hc q hq C) : V4.SourceSelfNonzero C :=
  sourceSelfNonzero_of_localPearlModels C _ _ _ h

end JainFirst.PaperFaithful
