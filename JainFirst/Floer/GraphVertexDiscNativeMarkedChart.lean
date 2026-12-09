module

public import JainFirst.Floer.GraphVertexDiscNativeMarked
public import JainFirst.Floer.GraphDiscNativeMarkedChart
import all JainFirst.Floer.GraphVertexDiscNativeMarked
import all JainFirst.Floer.GraphDiscNativeMarkedChart
import all JainFirst.Floer.GraphDiscPiMarkedChart
import all JainFirst.Floer.GraphVertexDiscRegroup

/-!
# Actual native graph-vertex quotient charts from the retained factor zeros

The original completed product zero space is mapped into the original
full-class marked conformal quotient.  Whenever the supplied factor
charts realize their own retained physical maps, the constructed chart
realizes the literal regrouped product of those maps.  The same active
representative and its mark are used; no evaluation-based representative
substitution occurs.  The remaining analytic task is constructing all
required inactive zero charts on the retained factor sections.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (P : V → ℂ → Submodule ℝ F) (v : V) (i : Fin 3)
  (p₀ : G.vertexConstraint)


variable (σ : (RealCompactDiscW1p (p := p) (P v)) →L[ℝ] (ℝ × ℝ))
  (f : (w : V) → (RealCompactDiscW1p (p := p) (P w)) → Lp F p (surfaceMeasure compactDiscNorm Floer.openDisc))
  (e : OpenPartialHomeomorph {x : σ.ker // f v x.val = 0}
    (DiscModuli triangleProductStructure 1 (trineDiagonalBasis i)))
  (g : ∀ w : {w : V // w ≠ v},
    OpenPartialHomeomorph {x : (RealCompactDiscW1p (p := p) (P w.val)) // f w.val x = 0} TrineLevel)

/-- The native completed slice charts the original full graph-class
quotient by the exact original one-active-factor decomposition. -/
def graphVertexDiscNativeMarkedOpenChart :
    OpenPartialHomeomorph
      {x : (graphDiscPiSlice (p := p) P v σ).ker //
        graphDiscPiResidual (p := p) P f x.val = 0}
      (DiscModuli (potentialProductStructure (Dart E)) 1
        (graphVertexDiscClass G φ v i p₀)) :=
  (graphDiscNativeMarkedPiOpenChart P v σ f e g).trans
    (graphVertexNativeMarkedDecomposition G φ v i p₀).symm.toOpenPartialHomeomorph

/-- The quotient attachment leaves the original product chart source
unchanged. -/
theorem graphVertexDiscNativeMarkedOpenChart_source :
    (graphVertexDiscNativeMarkedOpenChart G φ P v i p₀ σ f e g).source =
      (graphDiscNativeMarkedPiOpenChart P v σ f e g).source := by
  simp only [graphVertexDiscNativeMarkedOpenChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]

/-- The original quotient target is exactly the factor chart target,
read through the actual conformal-quotient decomposition. -/
theorem graphVertexDiscNativeMarkedOpenChart_mem_target
    (q : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphVertexDiscClass G φ v i p₀)) :
    q ∈ (graphVertexDiscNativeMarkedOpenChart G φ P v i p₀ σ f e g).target ↔
      (graphVertexNativeMarkedDecomposition G φ v i p₀ q).1 ∈ e.target ∧
      ∀ w, (graphVertexNativeMarkedDecomposition G φ v i p₀ q).2 w ∈ (g w).target := by
  change (True ∧ graphVertexNativeMarkedDecomposition G φ v i p₀ q ∈
    (graphDiscNativeMarkedPiOpenChart P v σ f e g).target) ↔ _
  rw [true_and, graphDiscNativeMarkedPiOpenChart_mem_target]

/-- An actual active representative is inserted with precisely the
inactive points read by the same completed zero variables. -/
theorem graphVertexDiscNativeMarkedOpenChart_apply_rep
    (x : {x : (graphDiscPiSlice (p := p) P v σ).ker //
      graphDiscPiResidual (p := p) P f x.val = 0})
    (u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (hu : e (graphDiscPiSlicedZeroHomeomorph P v σ f x).1 = Quotient.mk _ u) :
    graphVertexDiscNativeMarkedOpenChart G φ P v i p₀ σ f e g x =
      Quotient.mk _ (graphVertexNativeMarkedProduct G φ v i p₀ u
        (fun w ↦ g w ((graphDiscPiSlicedZeroHomeomorph P v σ f x).2 w))) := by
  change (graphVertexNativeMarkedDecomposition G φ v i p₀).symm
    (graphDiscNativeMarkedPiOpenChart P v σ f e g x) = _
  rw [graphDiscNativeMarkedPiOpenChart_apply, hu,
    graphVertexNativeMarkedDecomposition_symm_rep]

/-- Attaching the actual native quotient also attaches the actual
physical product map, with one common source mark.  The hypotheses
concern only the retained individual factor charts. -/
theorem graphVertexDiscNativeMarkedOpenChart_physical
    (m : (w : V) → (RealCompactDiscW1p (p := p) (P w)) → ℂ → TrineProduct)
    (he : ∀ x ∈ e.source,
      ∃ u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i),
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        EqOn u.map.val (m v x.val.val) closedDisc ∧ e x = Quotient.mk _ u)
    (hg : ∀ (w : {w : V // w ≠ v}) (x), x ∈ (g w).source →
      ∀ z ∈ closedDisc, m w.val x.val z = (g w x).val)
    (x : {x : (graphDiscPiSlice (p := p) P v σ).ker //
      graphDiscPiResidual (p := p) P f x.val = 0})
    (hx : x ∈ (graphVertexDiscNativeMarkedOpenChart G φ P v i p₀ σ f e g).source) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1
        (graphVertexDiscClass G φ v i p₀),
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      EqOn u.map.val
        (fun z ↦ (graphVertexRegroupDiffeomorph G φ).symm
          (fun w ↦ m w (graphDiscPiDomainEquiv P x.val.val w) z)) closedDisc ∧
      graphVertexDiscNativeMarkedOpenChart G φ P v i p₀ σ f e g x = Quotient.mk _ u := by
  rw [graphVertexDiscNativeMarkedOpenChart_source] at hx
  obtain ⟨ha, hc⟩ := (graphDiscNativeMarkedPiOpenChart_mem_source P v σ f e g x).1 hx
  let H := graphDiscPiSlicedZeroHomeomorph P v σ f
  obtain ⟨u, hmark, hmap, hu⟩ := he (H x).1 ha
  let c : {w : V // w ≠ v} → TrineLevel := fun w ↦ g w ((H x).2 w)
  refine ⟨graphVertexNativeMarkedProduct G φ v i p₀ u c, ?_, ?_,
    graphVertexDiscNativeMarkedOpenChart_apply_rep G φ P v i p₀ σ f e g x u hu⟩
  · rw [graphVertexNativeMarkedProduct_mark]
    exact hmark
  · intro z hz
    apply (graphVertexRegroupDiffeomorph G φ).injective
    change graphVertexRegroupDiffeomorph G φ
      ((graphVertexNativeMarkedProduct G φ v i p₀ u c).map.val z) =
      graphVertexRegroupDiffeomorph G φ
        ((graphVertexRegroupDiffeomorph G φ).symm
          (fun w ↦ m w (graphDiscPiDomainEquiv P x.val.val w) z))
    rw [graphVertexNativeMarkedProduct_grouped,
      (graphVertexRegroupDiffeomorph G φ).apply_symm_apply]
    funext w
    by_cases hw : w = v
    · subst w
      rw [Function.update_self]
      exact hmap hz
    · rw [Function.update_of_ne hw]
      have hpoint := graphVertexNativeMarkedPoint_inactive G φ v i (Quotient.mk _ u) c ⟨w, hw⟩
      rw [hpoint]
      exact (hg ⟨w, hw⟩ ((H x).2 ⟨w, hw⟩) (hc ⟨w, hw⟩) z hz).symm

end JainFirst.NativeInterface.V2
