module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSeedJetBackground
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonValueTube
public import JainFirst.NativeInterface.V2.BlockSeedPolygonCollarSolution
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.SliceBlockGeometry

/-! The actual selected native polygon supplies its reference tube, bounded
first-jet feature map, and unseeded collar equation on one fixed chart. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Option V2.Label) (d₀ : NormalizedDomain n)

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
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X (Subtype.val d₀))
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry κ hκ
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))


variable (δ : ℝ)

local notation "D" => Dart E
local notation "J₀" => potentialProductStructure D
local notation "hJ" => Native.Slice.Block.productStructure_compatible D
local notation "B" => (Fin (n-2) → ℝ)
local notation "L" => V2.decoratedLabels G
local notation "Base" => blockFloerGeometry pair (J₀) (hJ) degree
local notation "Selected" a:max => blockSeedParameterGeometry κ hκ (Base) a
local notation "Q" => FloerGeometry.polygonData (Selected a) n X (Subtype.val d₀)
local notation "labels" => FloerGeometry.sideLabels X
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Feature" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ

include hH hRound x z in
/-- Construct the original W¹,⁴ target tube and its actual bounded background
from the native selected polygon, using its own end equation and finite energy. -/
theorem exists_graphPolygonSeed_tube_and_background (hδ : 0 ≤ δ) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (background : d₀.val.surface →ᵇ (Feature × (Feature × Feature)))
      (T : PolygonValueTube (I := sphereProductModel D) (M := D → UnitSphere) d₀.val (S)
        (GraphPolygonReferenceField.planes G φ (labels) A u.onSide) 4),
      T.tube = A.tube G φ (labels) ∧
      (∀ w : d₀.val.surface, background w = polygonFeatureFirstJet d₀.val (S) A.features w.val) ∧
      HarmonicBlockCollarSolution pair (J₀) (hJ) degree X d₀ u.toFun ∧
      ∃ C : ℝ, 0 < C ∧ ∀ w v (hv : v ∈ Metric.ball (0 : Fibre) T.radius) (k : Fibre),
        ‖tangentSpaceCastModel (sphereProductModel D) (T.tube (w,v)) (T.vertical w v hv k)‖ ≤ C * ‖k‖ ∧
        ‖k‖ ≤ C * ‖tangentSpaceCastModel (sphereProductModel D) (T.tube (w,v)) (T.vertical w v hv k)‖ := by
  obtain ⟨A,background,hBackground⟩ :=
    exists_graphPolygonSeedJetBackground G φ pair hH hRound degree κ hκ a hn X d₀.val x z u δ
  obtain ⟨hS,hC⟩ := blockSeedParameterGeometry_harmonicSobolev pair (J₀) (hJ) degree
    κ hκ a X d₀.val hn δ
  let _ : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨T,hTube,hNorm⟩ := A.exists_polygonValueTube G φ (labels) u.onSide (Q)
    hS hδ hC (p := (4 : ℝ≥0)) (by norm_num) u.smooth
  have hCollar := harmonicBlockCollarSolution_of_parameter pair (J₀) (hJ) degree X hn d₀
    u.toFun κ hκ a u.equation
  exact ⟨A,background,T,hTube,hBackground,hCollar,hNorm⟩

end JainFirst.Floer.V4
