module

public import JainFirst.Floer.GraphVertexDiscNativeMarkedCoverage
public import JainFirst.Floer.GraphStageDiscNativeMarkedCoverage
public import JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.Floer.GraphDiscBraneDimensions
import all JainFirst.Floer.GraphDiscSlicedRegularSection

/-!
# Actual native marked graph-disc charts in original brane dimensions

Every original native Maslov-two fibre point has one constructed physical
section whose nonlinear marked zero slice charts its original full-class
conformal quotient. Its full index is the intrinsic dimension of the same
brane plus two. Restricting that identical section to its retained marked
slice gives its actual onto Fredholm derivative of intrinsic index dim(L).
-/

public noncomputable section

open Function Manifold MeasureTheory Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section MarkedDerivative

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P : ℂ → Submodule ℝ E} {J : SmoothAlmostComplexStructure I M}
  {support : Set M} {B : DiscClass support} {u : MarkedDisc (L := support) J 1 B}

/-- The derivative of the identical nonlinear residual on the identical
slice charting the original conformal quotient is onto Fredholm, with
index lowered by exactly the two actual source automorphism directions. -/
theorem GraphDiscNativeMarkedSection.marked_regular {n : ℤ}
    (d : GraphDiscNativeMarkedSection (p := p) P J u (n + 2)) :
    let σ := d.normalization.slice
    let A := d.linearization.comp σ.ker.subtypeL
    HasFDerivAt (fun x : σ.ker ↦ d.residual x.val) A 0 ∧
      ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := σ.ker)
        (F := Lp E p (surfaceMeasure compactDiscNorm Floer.openDisc)) A ∧
      ContinuousLinearMap.index (𝕜 := ℝ) (E := σ.ker)
        (F := Lp E p (surfaceMeasure compactDiscNorm Floer.openDisc)) A = n ∧
      Surjective A := by
  let e := d.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection
  obtain ⟨hF, hI, hS⟩ := e.sliced_regular
  exact ⟨e.sliced_residual_hasFDerivAt, hF, by simpa only [add_sub_cancel_right] using hI, hS⟩

end MarkedDerivative

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Every original graph-vertex native fibre has a marked quotient chart
on one actual physical section, with full index dim(L_V)+2. -/
theorem exists_graphVertexNativeFibreMarkedSection_intrinsic (hq : 2 < q)
    (p₀ : G.vertexConstraint)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ none) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u
          ((Module.finrank ℝ (graphBranes G φ Floer.V2.Label.vertex).modelSpace : ℤ) + 2)) := by
  simpa only [graphDiscVertexBrane_dimension, Nat.cast_mul, Nat.cast_ofNat] using
    exists_graphVertexNativeFibreMarkedSection G φ hq p₀ a

omit [DecidableEq V] in
/-- Every original stage native fibre has the corresponding marked chart
on one actual section, with full index dim(L_s)+2; the fully replaced
stage is covered by its original empty Maslov-two fibre. -/
theorem exists_graphStageNativeFibreMarkedSection_intrinsic (hq : 2 < q)
    (s : Finset E) (p₀ : edgeStage s)
    (a : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p₀) :
    ∃ u : MarkedDisc (potentialProductStructure (Dart E)) 1 a.1.val,
      (Quotient.mk _ u : DiscModuli (potentialProductStructure (Dart E)) 1 a.1.val) = a.2.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      ∃ planes : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)),
        Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞)) planes
          (potentialProductStructure (Dart E)) u
          ((Module.finrank ℝ (nativeStageBrane s).modelSpace : ℤ) + 2)) := by
  simpa only [graphDiscStageBrane_dimension, Nat.cast_mul, Nat.cast_ofNat] using
    exists_graphStageNativeFibreMarkedSection G φ hq s p₀ a

end JainFirst.NativeInterface.V2
