module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonPositiveFirstJet
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonNegativeFirstJet
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonJetBackground
public import JainFirst.NativeInterface.V2.BlockSeedEndGeometry
public import JainFirst.Floer.HarmonicEndSideLabels
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Native.SliceBlockGeometry

/-! Native graph polygon backgrounds for the same selected all-arity seed data. -/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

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


include hH hRound hn x z

/-- Both original signed ends have bounded full Cartesian first jets for
the selected parameter, from the actual finite-energy polygon and its prescribed chords. -/
theorem exists_graphPolygonSeed_endFirstJet_bound :
    ∀ i : Fin (n + 1), ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖fderiv ℝ (polygonRawSpherePoint ∘ u.toFun ∘ (((FloerGeometry.polygonData (blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a) n X d)).endChart i).toFun) (s, t)‖ ≤ C := by
  have hEnds := blockSeedParameterGeometry_matchesEnds pair ((potentialProductStructure (Dart E))) ((Native.Slice.Block.productStructure_compatible (Dart E))) degree κ hκ a
  have hSelectedH : ∀ A B : Option V2.Label,
      (((blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a)).pairData A B).hamiltonian = (roundGraphHeightPairData G φ A B).hamiltonian := by
    simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_pairData,
      blockFloerGeometry_pairData] using hH
  have hSelectedRound : RoundGraphChordGraphNeighborhoods G ((blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a)).pairData := by
    simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_pairData,
      blockFloerGeometry_pairData] using hRound
  intro i
  induction i using Fin.cases with
  | zero =>
    have hSides (s : ℝ) (hs : s ≤ -1) :=
      blockSeedParameterGeometry_polygon_end_edges pair ((potentialProductStructure (Dart E))) ((Native.Slice.Block.productStructure_compatible (Dart E))) degree hn X d κ hκ a u 0
        (show (s, 0) ∈ endHalfStrip (decide ((0 : Fin (n + 1)) = 0)) from
          ⟨by simpa using (hs.trans (by norm_num : (-1 : ℝ) ≤ 0)), by norm_num⟩)
    have h := exists_roundGraphPolygon_negativeFirstJet_bound G φ ((blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a)) hEnds hSelectedH hSelectedRound
      X d u z rfl
      (fun s hs ↦ by simpa only [Fin.cases_zero] using (hSides s hs).1)
      (fun s hs ↦ by simpa only [Fin.cases_zero] using (hSides s hs).2)
    simpa [endFilter] using h
  | succ k =>
    have hSides (s : ℝ) (hs : 1 ≤ s) :=
      blockSeedParameterGeometry_polygon_end_edges pair ((potentialProductStructure (Dart E))) ((Native.Slice.Block.productStructure_compatible (Dart E))) degree hn X d κ hκ a u k.succ
        (show (s, 0) ∈ endHalfStrip (decide (k.succ = 0)) from
          ⟨by simpa [Fin.succ_ne_zero] using (zero_le_one.trans hs), by norm_num⟩)
    have h := exists_roundGraphPolygon_positiveFirstJet_bound G φ ((blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a)) hEnds hSelectedH hSelectedRound
      X d u k (x k) rfl
      (fun s hs ↦ by simpa only [Fin.cases_succ] using (hSides s hs).1)
      (fun s hs ↦ by simpa only [Fin.cases_succ] using (hSides s hs).2)
    simpa [endFilter, Fin.succ_ne_zero] using h

/-- The actual selected graph polygon supplies its own bounded native
background. No bound on its end derivatives is assumed. -/
theorem exists_graphPolygonSeedJetBackground (δ : ℝ) :
    ∃ (A : GraphPolygonReferenceField d u.toFun)
      (background : d.surface →ᵇ (((Fin (n + 1) → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ)) × (((Fin (n + 1) → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ)) × ((Fin (n + 1) → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ))))),
      ∀ w : d.surface, background w =
        polygonFeatureFirstJet d (harmonicPolygonSobolevData d hn δ) A.features w.val := by
  obtain ⟨hS, hC⟩ := blockSeedParameterGeometry_harmonicSobolev pair ((potentialProductStructure (Dart E))) ((Native.Slice.Block.productStructure_compatible (Dart E))) degree κ hκ a X d hn δ
  have hBounds := exists_graphPolygonSeed_endFirstJet_bound G φ pair hH hRound degree κ hκ a hn X d x z u
  choose C hC₀ hBound using hBounds
  obtain ⟨R, hR, hCut⟩ := exists_common_polygonEnd_cutoff
    (fun i s t ↦ ‖fderiv ℝ (polygonRawSpherePoint ∘ u.toFun ∘ (((FloerGeometry.polygonData (blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a) n X d)).endChart i).toFun) (s, t)‖ ≤ C i)
    hBound
  apply exists_graphPolygonJetBackground ((FloerGeometry.polygonData (blockSeedParameterGeometry κ hκ (blockFloerGeometry pair (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a) n X d)) hS hC (harmonicAffineEndRadii d hn)
    (blockSeedParameterGeometry_harmonicChart pair ((potentialProductStructure (Dart E))) ((Native.Slice.Block.productStructure_compatible (Dart E))) degree κ hκ a X d hn) u hR
  intro i
  refine ⟨C i, hC₀ i, fun q hq hlength ↦ ?_⟩
  exact hCut i q.1 hlength q.2 ((mem_interior_endHalfStrip_iff _ _).1 hq).2

end JainFirst.Floer.V4
