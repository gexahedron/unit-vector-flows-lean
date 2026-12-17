module

public import JainFirst.Floer.V4.PinnedEnds
import all JainFirst.Floer.V4.PinnedEnds
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Polygon

/-!
# Analytic presentations with pinned weighted norms

The underlying chart is the existing V4 chart. Its additional data are a smooth source
core and a cutoff length, with no analytic theorem fields. `RealizesPinned` requires
equivalence of its Banach norms with the actual `W^{1,4}_δ` and `L^4_δ` norms on the
strip ends. These are geometric tangent readings, not unconnected weight annotations.
The target residual is converted from disc to strip coordinates by the conformal scale.
All weighted integrability and norm comparisons are explicit open analytic predicates.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- Additional coordinate data only, with no realization, gap or Fredholm assertions. -/
structure PinnedOperatorChart {n : ℕ} (X : Fin (n + 1) → O) where
  /-- The original nonlinear Banach presentation. -/
  underlying : BanachOperatorChart D X
  /-- A smooth linear core whose density and norm are asserted separately. -/
  sourceCore : Submodule ℝ underlying.source
  /-- The start of the asymptotic norm charts. -/
  cutoff : ℝ

variable {n : ℕ} {X : Fin (n + 1) → O}
  (P : EndWeightData D) (A : PinnedOperatorChart D X)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The chosen end map at the centre of the nonlinear chart. -/
def pinnedEndMap (i : Fin (n + 1)) : ℝ × ℝ → ℂ :=
  ((D.polygonData n X (A.underlying.chart.domain 0)).endChart i).toFun

/-- The interior of an end beyond the chosen cutoff, using the same sign at both ends. -/
def pinnedEndRegion (i : Fin (n + 1)) : Set (ℝ × ℝ) :=
  {p | p ∈ endHalfStrip (decide (i = 0)) ∧ p.2 ∈ Ioo 0 1 ∧ A.cutoff < |p.1|}

/-- The compact part is the complement of the open end tails in the open disc. -/
def pinnedBulkRegion : Set ℂ :=
  openDisc \ ⋃ i : Fin (n + 1), pinnedEndMap D A i '' pinnedEndRegion D A i

/-- Infinitesimal map reading in the compact part of the original nonlinear chart. -/
def pinnedSourceBulk (b : A.underlying.source) (w : ℂ) : E :=
  A.underlying.chart.frame 0 w
    (mfderiv 𝓘(ℝ, A.underlying.source) I (fun c ↦ A.underlying.chart.map c w) 0 b)

/-- Differentiate the end-parametrized map, so moving punctures do not create spurious
nondecaying variations. The chord trivialization is fixed before the configuration. -/
def pinnedSourceEnd (b : A.underlying.source) (i : Fin (n + 1)) (p : ℝ × ℝ) : E :=
  endTangentRead (I := I) (endChoice D x z P.center i)
    (A.underlying.chart.map 0 (pinnedEndMap D A i p))
    (mfderiv 𝓘(ℝ, A.underlying.source) I
      (fun c ↦ A.underlying.chart.map c
        (((D.polygonData n X (A.underlying.chart.domain c)).endChart i).toFun p)) 0 b)

/-- Extend the observed target section by zero outside its observation domain. -/
def pinnedTargetBulk (y : A.underlying.target) (w : ℂ) : E := by
  classical
  exact if hw : w ∈ openDisc then A.underlying.chart.observe y ⟨w, hw⟩ else 0

/-- The target reading in strip coordinates: undo the residual frame, use the fixed chord
trivialization, and multiply by the conformal scale of the end chart. -/
def pinnedTargetEnd (y : A.underlying.target) (i : Fin (n + 1)) (p : ℝ × ℝ) : E :=
  ‖fderiv ℝ (pinnedEndMap D A i) p (1, 0)‖ •
    endTangentRead (I := I) (endChoice D x z P.center i)
      (A.underlying.chart.map 0 (pinnedEndMap D A i p))
      ((A.underlying.chart.frame 0 (pinnedEndMap D A i p)).symm
        (pinnedTargetBulk D A y (pinnedEndMap D A i p)))

/-- The `L^4` norm after multiplication by the fixed growing exponential. -/
def pinnedWeightedNorm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (δ : ℝ) (f : ℝ × ℝ → F) (S : Set (ℝ × ℝ)) : ℝ :=
  (eLpNorm (fun p ↦ sobolevEndMultiplier δ p • f p) 4 (volume.restrict S)).toReal

/-- The actual weighted source norm on smooth tangent vectors, including marked points. -/
def pinnedSourceNorm (b : A.underlying.source) : ℝ :=
  ‖fderiv ℝ (fun c i ↦ (A.underlying.chart.domain c).puncture i) 0 b‖ +
    (eLpNorm (pinnedSourceBulk D A b) 4 (volume.restrict (pinnedBulkRegion D A))).toReal +
    (eLpNorm (fderiv ℝ (pinnedSourceBulk D A b)) 4
      (volume.restrict (pinnedBulkRegion D A))).toReal +
    ∑ i, (pinnedWeightedNorm (endChoice D x z P.weight i) (pinnedSourceEnd D P A x z b i)
      (pinnedEndRegion D A i) +
      pinnedWeightedNorm (endChoice D x z P.weight i)
        (fderiv ℝ (pinnedSourceEnd D P A x z b i)) (pinnedEndRegion D A i))

/-- The actual weighted target norm, with the end-coordinate transformation included. -/
def pinnedTargetNorm (y : A.underlying.target) : ℝ :=
  (eLpNorm (pinnedTargetBulk D A y) 4 (volume.restrict (pinnedBulkRegion D A))).toReal +
    ∑ i, pinnedWeightedNorm (endChoice D x z P.weight i) (pinnedTargetEnd D P A x z y i)
      (pinnedEndRegion D A i)

/-- The specified norms are finite, and the Banach completion is the completion of the
smooth core in these norms. End frames are actual fixed chord charts, covering the entire
tail. Norm equivalence cannot be achieved by relabelling an arbitrary completion. -/
def RealizesPinned (u : D.Configurations X x z) : Prop :=
  OperatorChart.Realizes D A.underlying.chart u ∧ 0 < A.cutoff ∧
  IsCompact (closure (pinnedBulkRegion D A)) ∧
  closure (pinnedBulkRegion D A) ⊆ (A.underlying.chart.domain 0).surface ∧
  Dense (A.sourceCore : Set A.underlying.source) ∧
  (∀ i p, p ∈ pinnedEndRegion D A i →
    MDifferentiableAt 𝓘(ℝ, A.underlying.source) I
      (fun c ↦ A.underlying.chart.map c
        (((D.polygonData n X (A.underlying.chart.domain c)).endChart i).toFun p)) 0) ∧
  (∀ i p, p ∈ pinnedEndRegion D A i →
    A.underlying.chart.map 0 (pinnedEndMap D A i p) ∈
      (trivializationAt E (TangentSpace I) (endChoice D x z P.center i)).baseSet) ∧
  (∀ b ∈ A.sourceCore,
    ContDiffOn ℝ ∞ (pinnedSourceBulk D A b) (A.underlying.chart.domain 0).surface ∧
    MemLp (pinnedSourceBulk D A b) 4 (volume.restrict (pinnedBulkRegion D A)) ∧
    MemLp (fderiv ℝ (pinnedSourceBulk D A b)) 4
      (volume.restrict (pinnedBulkRegion D A)) ∧
    ∀ i, ContDiffOn ℝ ∞ (pinnedSourceEnd D P A x z b i) (pinnedEndRegion D A i) ∧
      MemLp (fun p ↦ sobolevEndMultiplier (endChoice D x z P.weight i) p •
        pinnedSourceEnd D P A x z b i p) 4 (volume.restrict (pinnedEndRegion D A i)) ∧
      MemLp (fun p ↦ sobolevEndMultiplier (endChoice D x z P.weight i) p •
        fderiv ℝ (pinnedSourceEnd D P A x z b i) p) 4
          (volume.restrict (pinnedEndRegion D A i))) ∧
  (∀ y : A.underlying.target,
    MemLp (pinnedTargetBulk D A y) 4 (volume.restrict (pinnedBulkRegion D A)) ∧
    ∀ i, MemLp (fun p ↦ sobolevEndMultiplier (endChoice D x z P.weight i) p •
      pinnedTargetEnd D P A x z y i p) 4 (volume.restrict (pinnedEndRegion D A i))) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ b ∈ A.sourceCore,
      c * ‖b‖ ≤ pinnedSourceNorm D P A x z b ∧ pinnedSourceNorm D P A x z b ≤ C * ‖b‖) ∧
    (∀ y : A.underlying.target,
      c * ‖y‖ ≤ pinnedTargetNorm D P A x z y ∧ pinnedTargetNorm D P A x z y ≤ C * ‖y‖)

/-- One family of pinned presentations, still with no analytic theorem fields. -/
abbrev AnalyticDataPinned :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (_u : D.Configurations X x z),
    PinnedOperatorChart D X

/-- Forget only the additional coordinate data, retaining the identical nonlinear section. -/
def AnalyticDataPinned.toAnalyticData (A : AnalyticDataPinned D) : AnalyticData D :=
  fun n X x z u ↦ (A n X x z u).underlying

/-- The pinned positive problems realize the specified weighted norms and are Fredholm. -/
def AnalyticRealizationPinned (A : AnalyticDataPinned D) : Prop :=
  AdmissibleEndWeights D P ∧
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    RealizesPinned D P (A (n + 1) X x z u) x z u ∧
      (A (n + 1) X x z u).underlying.linearization.IsFredholm

/-- Forgetting the norm restriction gives the original V4 realization on the same operators. -/
theorem analyticRealization_of_pinned (A : AnalyticDataPinned D)
    (h : AnalyticRealizationPinned D P A) :
    AnalyticRealization D (AnalyticDataPinned.toAnalyticData D A) := by
  intro n X x z u
  exact ⟨(h.2 n X x z u).1.1, (h.2 n X x z u).2⟩

end JainFirst.Floer.V4
