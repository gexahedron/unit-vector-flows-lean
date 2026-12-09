module

public import JainFirst.Floer.GraphStageDiscNativeMarked
public import JainFirst.Floer.GraphDiscNativeMarkedChart
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphDiscNativeMarkedChart
import all JainFirst.Floer.GraphDiscPiMarkedChart
import all JainFirst.Floer.GraphStageDiscRegroup

/-!
# Original native stage quotient charts from the retained factor zeros

The full native product zero slice charts the original full-class stage
quotient.  The chart has exact factor source and target clauses and
realizes the literal original physical product.  Every supplied active
representative and its source mark are retained in the insertion.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E F : Type} [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (s : Finset E) (P : E → ℂ → Submodule ℝ F)
  (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
  (σ : RealCompactDiscW1p (p := p) (P e) →L[ℝ] (ℝ × ℝ))
  (f : (j : E) → RealCompactDiscW1p (p := p) (P j) →
    Lp F p (surfaceMeasure compactDiscNorm Floer.openDisc))
  (α : OpenPartialHomeomorph {x : σ.ker // f e x.val = 0}
    (DiscModuli (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀)))
  (g : ∀ j : {j : E // j ≠ e},
    OpenPartialHomeomorph {x : RealCompactDiscW1p (p := p) (P j.val) // f j.val x = 0}
      (graphStageNativeEdgeSupport s j.val))

/-- The actual full native zero slice maps by an open chart to the
original marked conformal quotient of the selected full stage class. -/
def graphStageDiscNativeMarkedOpenChart :
    OpenPartialHomeomorph
      {x : (graphDiscPiSlice (p := p) P e σ).ker //
        graphDiscPiResidual (p := p) P f x.val = 0}
      (DiscModuli (potentialProductStructure (Dart E)) 1
        (graphStageDiscClass s e he b k p₀)) :=
  (graphDiscNativeMarkedPiOpenChart P e σ f α g).trans
    (graphStageNativeMarkedDecomposition s e he b k p₀).symm.toOpenPartialHomeomorph

/-- Attaching the original conformal quotient keeps the actual native
factor source neighbourhood. -/
theorem graphStageDiscNativeMarkedOpenChart_source :
    (graphStageDiscNativeMarkedOpenChart s P e he b k p₀ σ f α g).source =
      (graphDiscNativeMarkedPiOpenChart P e σ f α g).source := by
  simp only [graphStageDiscNativeMarkedOpenChart, OpenPartialHomeomorph.trans_source,
    Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ, Set.inter_univ]

/-- Original quotient points belong to the target exactly when their
original active orbit and inactive edge points lie in the factor targets. -/
theorem graphStageDiscNativeMarkedOpenChart_mem_target
    (q : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀)) :
    q ∈ (graphStageDiscNativeMarkedOpenChart s P e he b k p₀ σ f α g).target ↔
      (graphStageNativeMarkedDecomposition s e he b k p₀ q).1 ∈ α.target ∧
      ∀ j, (graphStageNativeMarkedDecomposition s e he b k p₀ q).2 j ∈ (g j).target := by
  change (True ∧ graphStageNativeMarkedDecomposition s e he b k p₀ q ∈
    (graphDiscNativeMarkedPiOpenChart P e σ f α g).target) ↔ _
  rw [true_and, graphDiscNativeMarkedPiOpenChart_mem_target]

/-- The chart is represented by literal insertion of the same active
representative and the same zero-chart constant edge points. -/
theorem graphStageDiscNativeMarkedOpenChart_apply_rep
    (x : {x : (graphDiscPiSlice (p := p) P e σ).ker //
      graphDiscPiResidual (p := p) P f x.val = 0})
    (u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (hu : α (graphDiscPiSlicedZeroHomeomorph P e σ f x).1 = Quotient.mk _ u) :
    graphStageDiscNativeMarkedOpenChart s P e he b k p₀ σ f α g x =
      Quotient.mk _ (graphStageNativeMarkedProduct s e he b k p₀ u
        (fun j ↦ g j ((graphDiscPiSlicedZeroHomeomorph P e σ f x).2 j))) := by
  change (graphStageNativeMarkedDecomposition s e he b k p₀).symm
    (graphDiscNativeMarkedPiOpenChart P e σ f α g x) = _
  rw [graphDiscNativeMarkedPiOpenChart_apply, hu,
    graphStageNativeMarkedDecomposition_symm_rep]

/-- The native quotient chart realizes the original full-stage physical
map on the closed disc, with precisely the given active source mark.
Only physical correctness of the individual retained factor charts is
assumed. -/
theorem graphStageDiscNativeMarkedOpenChart_physical
    (m : (j : E) → RealCompactDiscW1p (p := p) (P j) → ℂ → UnitSphere × UnitSphere)
    (hα : ∀ x ∈ α.source,
      ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
          (graphStageNativeActiveClass s e he b k p₀),
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        EqOn (fun z ↦ (u.map.val z ((),false), u.map.val z ((),true)))
          (m e x.val.val) closedDisc ∧ α x = Quotient.mk _ u)
    (hg : ∀ (j : {j : E // j ≠ e}) (x), x ∈ (g j).source →
      ∀ z ∈ closedDisc, m j.val x.val z = (g j x).val)
    (x : {x : (graphDiscPiSlice (p := p) P e σ).ker //
      graphDiscPiResidual (p := p) P f x.val = 0})
    (hx : x ∈ (graphStageDiscNativeMarkedOpenChart s P e he b k p₀ σ f α g).source) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1
        (graphStageDiscClass s e he b k p₀),
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      EqOn u.map.val
        (fun z ↦ (graphStageRegroupDiffeomorph (E := E)).symm
          (fun j ↦ m j (graphDiscPiDomainEquiv P x.val.val j) z)) closedDisc ∧
      graphStageDiscNativeMarkedOpenChart s P e he b k p₀ σ f α g x = Quotient.mk _ u := by
  rw [graphStageDiscNativeMarkedOpenChart_source] at hx
  obtain ⟨ha, hc⟩ := (graphDiscNativeMarkedPiOpenChart_mem_source P e σ f α g x).1 hx
  let H := graphDiscPiSlicedZeroHomeomorph P e σ f
  obtain ⟨u, hmark, hmap, hu⟩ := hα (H x).1 ha
  let c : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val :=
    fun j ↦ g j ((H x).2 j)
  refine ⟨graphStageNativeMarkedProduct s e he b k p₀ u c, ?_, ?_,
    graphStageDiscNativeMarkedOpenChart_apply_rep s P e he b k p₀ σ f α g x u hu⟩
  · rw [graphStageNativeMarkedProduct_mark]
    exact hmark
  · intro z hz
    apply (graphStageRegroupDiffeomorph (E := E)).injective
    change graphStageRegroupDiffeomorph (E := E)
      ((graphStageNativeMarkedProduct s e he b k p₀ u c).map.val z) =
      graphStageRegroupDiffeomorph (E := E)
        ((graphStageRegroupDiffeomorph (E := E)).symm
          (fun j ↦ m j (graphDiscPiDomainEquiv P x.val.val j) z))
    rw [graphStageNativeMarkedProduct_grouped,
      (graphStageRegroupDiffeomorph (E := E)).apply_symm_apply]
    funext j
    by_cases hj : j = e
    · subst j
      rw [Function.update_self]
      exact hmap hz
    · rw [Function.update_of_ne hj]
      have hpoint := graphStageNativeMarkedPoint_inactive s e he b k p₀
        (Quotient.mk _ u) c ⟨j,hj⟩
      rw [hpoint]
      exact (hg ⟨j,hj⟩ ((H x).2 ⟨j,hj⟩) (hc ⟨j,hj⟩) z hz).symm

end JainFirst.NativeInterface.V2
