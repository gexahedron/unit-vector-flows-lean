module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonPositiveLongitudinalLp
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonNegativeLongitudinalLp
public import JainFirst.NativeInterface.V2.BlockSeedEndGeometry
public import JainFirst.Floer.HarmonicEndSideLabels
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.SliceBlockGeometry

/-! The genuine longitudinal reference jet is square-integrable for the same selected all-arity seed family. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {Λ V E : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
  (κ : ℕ → Λ → ℂ → (Dart E → UnitSphere) → ℂ →L[ℝ] ℝ)
  (hκ : ∀ r v, ContMDiff
    (𝓘(ℝ, Λ).prod (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E)))) 𝓘(ℝ) ∞
    (fun p : Λ × ℂ × (Dart E → UnitSphere) ↦ κ r p.1 p.2.1 p.2.2 v))
  (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)

variable (x : ∀ i : Fin n,
    (blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X i.castSucc) (X i.succ))
  (z : (blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X 0) (X (Fin.last n)))
  (u : Polygon
    ((blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X d)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))


local notation "J₀" => potentialProductStructure (Dart E)
local notation "hJ" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "L" Y => V2.decoratedLabels G Y
local notation "D" => blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (J₀) (hJ) degree) a
local notation "Q" => FloerGeometry.polygonData
  (blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (J₀) (hJ) degree) a) n X d


include hH hRound hn x z

/-- The actual selected polygon has square-integrable ambient longitudinal
derivatives on every prescribed signed end. -/
theorem memLp_graphPolygonSeed_end_longitudinal :
    ∀ i : Fin (n + 1),
      MemLp (fun q : ℝ × ℝ ↦ fderiv ℝ (sphereProductInclusion (Dart E) ∘
        u.toFun ∘ ((Q).endChart i).toFun) q (1,0)) 2
        ((volume : Measure (ℝ × ℝ)).restrict (interior (endHalfStrip (decide (i = 0))))) := by
  have hEnds := blockSeedParameterGeometry_matchesEnds pair (J₀) (hJ) degree κ hκ a
  have hSelectedH : ∀ A B : Option V2.Label,
      ((D).pairData A B).hamiltonian = (roundGraphHeightPairData G φ A B).hamiltonian := by
    simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_pairData,
      blockFloerGeometry_pairData] using hH
  have hSelectedRound : RoundGraphChordGraphNeighborhoods G (D).pairData := by
    simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_pairData,
      blockFloerGeometry_pairData] using hRound
  intro i
  induction i using Fin.cases with
  | zero =>
    have hSides (s : ℝ) (hs : s ≤ -1) :=
      blockSeedParameterGeometry_polygon_end_edges pair (J₀) (hJ) degree hn X d κ hκ a u 0
        (show (s, 0) ∈ endHalfStrip (decide ((0 : Fin (n + 1)) = 0)) from
          ⟨by simpa using (hs.trans (by norm_num : (-1 : ℝ) ≤ 0)), by norm_num⟩)
    have h := memLp_roundGraphPolygon_negative_longitudinal G φ (D) hEnds hSelectedH hSelectedRound
      X d u z rfl
      (fun s hs ↦ by simpa only [Fin.cases_zero] using (hSides s hs).1)
      (fun s hs ↦ by simpa only [Fin.cases_zero] using (hSides s hs).2)
    exact h
  | succ k =>
    have hSides (s : ℝ) (hs : 1 ≤ s) :=
      blockSeedParameterGeometry_polygon_end_edges pair (J₀) (hJ) degree hn X d κ hκ a u k.succ
        (show (s, 0) ∈ endHalfStrip (decide (k.succ = 0)) from
          ⟨by simpa [Fin.succ_ne_zero] using (zero_le_one.trans hs), by norm_num⟩)
    have h := memLp_roundGraphPolygon_positive_longitudinal G φ (D) hEnds hSelectedH hSelectedRound
      X d u k (x k) rfl
      (fun s hs ↦ by simpa only [Fin.cases_succ] using (hSides s hs).1)
      (fun s hs ↦ by simpa only [Fin.cases_succ] using (hSides s hs).2)
    exact h

end JainFirst.Floer.V4
