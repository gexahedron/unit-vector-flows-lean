module

public import JainFirst.Pairwise.CobordismFixedBoundarySameEndRegularityCover

/-! Intersect the actual parameter sets across all ordered end strata
without choosing a common anchor map across different asymptotic ends. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped Manifold ContDiff ENNReal

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance orderedEndsRegularityFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance orderedEndsRegularityFiniteFour : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

variable {M A Λ E H : Type} [MetricSpace M] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup Λ] [CompleteSpace Λ] [SecondCountableTopology Λ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]


/-- For one family of actual strips with a shared end rate, a local
regularity cover in each ordered end stratum yields one dense Gδ set
of parameters across all countably many strata. -/
theorem exists_cobordismFixedBoundary_denseRegularParameters_of_orderedEndCovers
    {D : Type} [Countable D] {X : D → Type}
    (param : ∀ d, X d → Λ) (m : ∀ d, X d → C(Square, M)) (Regular : ∀ d, X d → Prop)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) {δ rate : ℝ} (hδ : 0 ≤ δ) (hRate : δ < rate)
    (ends : D → Bool → M)
    (hSmooth : ∀ d x, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (m d x)) closedStrip)
    (hEnd : ∀ d x out, CobordismFixedBoundaryEndReadoutJets I (stripMap (m d x))
      (ends d out) out rate)
    (hLocal : ∀ d (x : X d), ∃ (r η rW : ℝ) (Bad : Set Λ), 0 < r ∧ 0 < η ∧ 0 < rW ∧
      IsClosed Bad ∧ IsNowhereDense Bad ∧ ∀ y : X d,
        ‖param d y - param d x‖ < r → param d y ∉ Bad →
        let b : Point → A := fun z ↦ i (stripMap (m d y) z) - i (stripMap (m d x) z)
        (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
        ∀ hb : MemLp (stripJet δ b) 4 μ, ‖hb.toLp (stripJet δ b)‖ < rW → Regular d y) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧ ∀ d x, param d x ∈ Good → Regular d x := by
  classical
  choose Good hDense hGδ hGood using fun d ↦
    exists_cobordismFixedBoundary_denseRegularParameters_of_sameEndCover
      (param d) (m d) (Regular d) i hi hδ hRate (ends d) (hSmooth d) (hEnd d) (hLocal d)
  refine ⟨⋂ d, Good d,dense_iInter_of_Gδ hGδ hDense,IsGδ.iInter hGδ,?_⟩
  intro d x hx
  exact hGood d x (mem_iInter.1 hx d)

end JainFirst.Pairwise
