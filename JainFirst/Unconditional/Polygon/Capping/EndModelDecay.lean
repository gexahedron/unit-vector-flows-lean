module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonPreferredEndC1
public import JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
public import JainFirst.Unconditional.Polygon.Capping.TailModelDecay

/-!
# The graph polygon end model with its decay to the constant model exported

`exists_roundGraphPolygonEnd_invertibleTailModel_decay`: the conclusion of
`V4.exists_roundGraphPolygonEnd_invertibleTailModel` plus the decay of the chart jet symbol of the
polygon end to the constant symbol `stripTailConstantSymbol (c.principal 0)` (from
`Capping.exists_invertible_geometric_halfStripTailModel_decay`).
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Floer JainFirst.Floer.V4
open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (A : FloerGeometry (I := sphereProductModel (Dart E))
    (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  (hA : A.MatchesEnds)
  (hH : ∀ X Y : Option V2.Label,
    (A.pairData X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G A.pairData)
  {n : ℕ} (X : Fin (n+1) → Option V2.Label) (d : PolygonDomain n)
  {labels : Fin (n+1) → Set (Dart E → UnitSphere)}
  {ends : Fin (n+1) → C(ChordInterval,Dart E → UnitSphere)}
  (u : Polygon (A.polygonData n X d) labels ends) (i : Fin (n+1))

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "L" Y => V2.decoratedLabels G Y
local notation "B" => A.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (A.polygonData n X d) i)
local notation "w" => chordFlowRawEnd B (u.toFun ∘ (e))
local notation "ℓ" => endFilter (decide (i=0))
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "Symbol" => ((Fibre × Fibre × Fibre) →L[ℝ] Fibre)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include hA hH hRound in
/-- In the chosen simultaneous chart, the full coefficient of the original
polygon end has an invertible full-strip model. Its limiting inverse can be
taken from `exists_roundGraphHeight_uniform_normalizedEndModels` at the
already selected weight. -/
theorem exists_roundGraphPolygonEnd_invertibleTailModel_decay (a b : Option V2.Label)
    (hB : (B) = A.pairData a b)
    (g : HamiltonianChord B (L a) (L b)) (hg : ends i = g.val)
    (hLower : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s,0)) ∈ L a)
    (hUpper : ∀ s : ℝ, (if i = 0 then s ≤ -1 else 1 ≤ s) → u.toFun ((e) (s,1)) ∈ L b)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞)
    (hψ : g.val chordStart ∈ ψ.source) (hzero : ψ (g.val chordStart) = 0)
    (c : StripTransverseModel Fibre)
    (hCenter : (J₀).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    (δ : ℝ) (hInv : (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible) :
    ∃ R ≥ (1 : ℝ), ∃ model : Lp Symbol ∞ (μ),
      (∀ᵐ q ∂(μ), R ≤ signedStripTailLength (decide (i=0)) q →
        model q = stripEndChartJetSymbol (J₀) ψ (w) q) ∧
      (stripJetOperator δ c.planes 4 model).IsInvertible ∧
      ∀ ε > (0 : ℝ), ∃ L' : ℝ, ∀ q ∈ openStrip, L' < signedStripTailLength (decide (i=0)) q →
        ‖stripEndChartJetSymbol (J₀) ψ (w) q - stripTailConstantSymbol (c.principal 0)‖ ≤ ε := by
  obtain ⟨γ,hγ,hC1⟩ := exists_roundGraphPolygonEnd_preferredChartC1
    G φ A hA hH hRound X d u i a b hB g hg hLower hUpper ψ hψ hzero
  obtain ⟨C,hC,hProfile⟩ := hC1 (γ/2) (half_pos hγ) (half_lt_self hγ)
  have habs : Tendsto (fun s : ℝ ↦ |s|) (ℓ) atTop := by
    by_cases hi : i = 0
    · simpa [endFilter,hi] using tendsto_abs_atBot_atTop
    · simpa [endFilter,hi] using tendsto_abs_atTop_atTop
  have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-(γ/2) * |s|)) (ℓ) (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (habs.const_mul_atTop (half_pos hγ))
  have hTarget : (0 : Fibre) ∈ ψ.target := hzero ▸ ψ.map_source hψ
  have hu := contMDiffOn_polygonEndFlow A (sphereProductForm_isSymplectic (Dart E)).isNondegenerate X d u i
  have hI : (stripConstantPrincipal ((J₀).chartPushforward ψ.toOpenPartialHomeomorph 0)
      δ (fun b _ ↦ c.planes b 0) 4).IsInvertible := by
    rw [hCenter]
    exact hInv
  rw [← hCenter]
  exact exists_invertible_geometric_halfStripTailModel_decay (decide (i=0)) (J₀) ψ
    hTarget (w) hu hρ hC hProfile δ 4 (fun b ↦ c.planes b 0) hI

end JainFirst.Unconditional.Polygon.Capping
