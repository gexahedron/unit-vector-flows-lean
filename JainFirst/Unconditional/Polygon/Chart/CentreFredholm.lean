module

public import JainFirst.Unconditional.Polygon.Chart.SelectedRealized
public import JainFirst.NativeInterface.GraphPolygonBodyFredholm

/-!
# Centre Fredholmness from polygon end models (package C2, reduction)

`PolygonEndModels hn R cutoff D` is exactly the end input of
`PolygonBodyLocalization.graphPolygon_isFredholm_of_endModels`: per end `i`, Banach model spaces
with an isomorphism `eEnd i`, read/write maps on the literal source and target completions whose
two commutators with `D` are compact, and whose compositions are multiplication by the end cutoff
`R.endCutoff cutoff i` of the harmonic end partition (value slot on the source).

`exists_selectedNativeChart_realized_of_endModels`: the realized selected native chart of
`exists_selectedNativeChart_realized`, with the centre Fredholm hypothesis replaced by end models of
the literal fixed-domain derivative at the centre. The body (interior and boundary patches) is
discharged by `graphPolygon_isFredholm_of_endModels` from the native body row of that derivative.

What remains of C2: construct `PolygonEndModels` for the centre derivative (actual chart frames
`exists_bounded_graphPolygonEndChartFrame`, `exists_bounded_graphPolygonEndTargetFrames`, tail models
`exists_roundGraphPolygonEnd_invertibleTailModel`, read/write maps `readEndW1p`, `writeEndW1p`,
`readEndLp`, `writeEndLp`, compact value errors `isCompactOperator_endWeightedValueRead_mul`), see
`research/agents/gate2/STATE.md`.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

namespace JainFirst.Unconditional.Polygon.Chart

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **End models** of an operator on the native polygon completion (the end input of
`graphPolygon_isFredholm_of_endModels`). -/
def PolygonEndModels {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {d : Domain n} (hn : 1 ≤ n) (R : AffineEndRadii d hn) (cutoff : ℝ) {S : SobolevData}
    {F : Fin (n + 1) → ℂ → Submodule ℝ V}
    (D : PolygonW1p S d F 4 →L[ℝ] PolygonLp (V := V) S 4) : Prop :=
  ∃ (Xe Ye : Fin (n + 1) → Type) (_iXg : ∀ i, NormedAddCommGroup (Xe i))
    (_iXs : ∀ i, NormedSpace ℝ (Xe i)) (_iYg : ∀ i, NormedAddCommGroup (Ye i))
    (_iYs : ∀ i, NormedSpace ℝ (Ye i))
    (eEnd : ∀ i, Xe i ≃L[ℝ] Ye i)
    (readEndX : ∀ i, PolygonW1p S d F 4 →L[ℝ] Xe i)
    (writeEndX : ∀ i, Xe i →L[ℝ] PolygonW1p S d F 4)
    (readEndY : ∀ i, PolygonLp (V := V) S 4 →L[ℝ] Ye i)
    (writeEndY : ∀ i, Ye i →L[ℝ] PolygonLp (V := V) S 4),
    (∀ i, IsCompactOperator
      ((eEnd i).toContinuousLinearMap.comp (readEndX i) - (readEndY i).comp D)) ∧
    (∀ i, IsCompactOperator
      (D.comp (writeEndX i) - (writeEndY i).comp (eEnd i).toContinuousLinearMap)) ∧
    (∀ i (v : PolygonW1p S d F 4),
      (fun z ↦ ((writeEndX i (readEndX i v)).val z).1) =ᵐ[S.measure]
        fun z ↦ R.endCutoff cutoff i z • (v.val z).1) ∧
    (∀ i (v : PolygonLp (V := V) S 4), (writeEndY i (readEndY i v) : ℂ → V) =ᵐ[S.measure]
      fun z ↦ R.endCutoff cutoff i z • v z)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Fredholmness of a graph polygon operator from its end models**, for an operator in the
native body-row form on the reference domain. -/
theorem isFredholm_of_polygonEndModels {n : ℕ} {d : Domain n}
    (labels : Fin (n + 1) → Option V2.Label)
    {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
    (hSide : ∀ i, MapsTo u (d.side i) (V2.decoratedLabels G (labels i)))
    {S : SobolevData} {τ σ : ℂ → ℂ} (hn : 1 ≤ n) (R : AffineEndRadii d hn) {cutoff : ℝ}
    (hcutoff : 0 ≤ cutoff)
    (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) d S
      (A.planes G φ labels hSide) 4)
    (hS : S.Valid d) (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    (C : ℂ → AlmostComplexStructure (Dart E → EuclideanSpace ℝ (Fin 2)))
    (hComp : ∀ z ∈ d.surface,
      (GraphPolygonReferenceField.modelSymplecticForm u).Compatible (C z))
    {Jc Bc : ℂ → (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))}
    (hJc : ContDiffOn ℝ ∞ Jc d.surface) (hBc : ContDiffOn ℝ ∞ Bc d.surface)
    (hCJ : EqOn (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) Jc d.surface)
    (D : PolygonW1p S d (A.planes G φ labels hSide) 4 →L[ℝ]
      PolygonLp (V := Dart E → EuclideanSpace ℝ (Fin 2)) S 4)
    (hD : ∀ x : PolygonW1p S d (A.planes G φ labels hSide) 4, (D x : ℂ → _) =ᵐ[S.measure]
      fun z ↦ PolygonBodyLocalization.nativeBodyJetRow (polygonPartnerCoordinates S d d τ σ z)
        (Jc z) (Bc z) (x.val z))
    (hEnd : PolygonEndModels hn R cutoff D) : D.IsFredholm := by
  obtain ⟨Xe, Ye, iXg, iXs, iYg, iYs, eEnd, readEndX, writeEndX, readEndY, writeEndY,
    hEndIn, hEndOut, hEndX, hEndY⟩ := hEnd
  exact PolygonBodyLocalization.graphPolygon_isFredholm_of_endModels G φ labels A hSide hn R
    hcutoff T hS hτ hσ C hComp hJc hBc hCJ D hD eEnd readEndX writeEndX readEndY writeEndY
    hEndIn hEndOut hEndX hEndY

variable (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → Λ →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,Λ →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞ (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))
  (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Option V2.Label) (d₀ : NormalizedDomain n)

variable (x : ∀ i : Fin n,
    (blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X i.castSucc) (X i.succ))
  (z : (blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X 0) (X (Fin.last n)))
  (u : Floer.Polygon
    ((blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X
          (Subtype.val d₀))
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry (fun r y w q ↦ κ r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM κ hκ)
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))

variable (δ : ℝ)

local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "J₀" => potentialProductStructure Dt
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "η" => (fun r y w q ↦ κ r w q y)
local notation "hη" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ
local notation "Base" => blockFloerGeometry pair (J₀) (hJ) degree
local notation "Selected" y:max => blockSeedParameterGeometry (η) (hη) (Base) y
local notation "labels" => FloerGeometry.sideLabels X
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "B" => (Fin (n-2) → ℝ)
local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "planes" A:max => GraphPolygonReferenceField.planes G φ (labels) A u.onSide
local notation "Wₕ" A:max => PolygonW1p (Sₕ) d₀.val (planes A) 4

include hH hRound x z in
/-- **The realized selected native chart from centre end models.** As
`exists_selectedNativeChart_realized`, with the centre Fredholm hypothesis replaced by end models
(for some radii and cutoff) of the literal fixed-domain derivative at the centre. -/
theorem exists_selectedNativeChart_realized_of_endModels (hδ : 0 < δ)
    (hBoundary : ∀ a b t, t = 0 ∨ t = 1 →
      (pair a b).complexStructure.freezeSmooth t = (J₀)) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
      (N : (Wₕ A) × B → PolygonLp (V := Fibre) (Sₕ) 4) (region : Set ((Wₕ A) × B)),
      IsOpen region ∧ ((0 : Wₕ A), Center) ∈ region ∧ N (0, Center) = 0 ∧
      region ⊆ T.region (Src).transportParameters ∧ ContDiffOn ℝ ∞ N region ∧
      (∀ w ∈ d₀.val.surface, T.tube (w, 0) = u.toFun w) ∧
      (∀ b ∈ region, N b = 0 → ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
        ∃ w : Floer.Polygon ((Selected a).polygonData n X ((Src).domain b.2))
          ((V2.decoratedLabels G) ∘ (labels)) ((Selected a).endPaths X x z),
          w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) ∧
      ((∃ (hn' : 1 ≤ n) (R : AffineEndRadii d₀.val hn') (cutoff : ℝ), 0 ≤ cutoff ∧
          PolygonEndModels hn' R cutoff
            ((fderiv ℝ N (0, Center)).comp (ContinuousLinearMap.inl ℝ (Wₕ A) B))) →
        ((fderiv ℝ N (0, Center)).comp (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm) ∧
      ∀ gap : Fin (n + 1) → ℝ, δ < gap 0 →
        ((fderiv ℝ N (0, Center)).comp (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm →
        ((((fderiv ℝ N (0, Center)).comp
            (ContinuousLinearMap.inl ℝ (Wₕ A) B)).index : ZMod 2) =
          (∑ i, (Selected a).degree (X i.castSucc) (X i.succ) (x i)) -
            (Selected a).degree (X 0) (X (Fin.last n)) z) →
        Surjective (fderiv ℝ N (0, Center)) →
        ∃ Vc : Set ((Wₕ A) × B), IsOpen Vc ∧ ((0 : Wₕ A), Center) ∈ Vc ∧ Vc ⊆ region ∧
          ∀ region' : Set ((Wₕ A) × B), IsOpen region' → region' ⊆ Vc →
          ∀ (represent : {b // b ∈ region' ∧ N b = 0} → (Selected a).Configurations X x z)
            (quotientChart : OpenPartialHomeomorph {b // N b = 0} ((Selected a).Moduli X x z))
            (c : PolygonChart (Selected a) X x z 4),
            c = nativePolygonChart (Selected a) hn X x z d₀ T N region' represent quotientChart →
            (∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
              (c.represent b).val.1 = c.domain b.val.2 ∧
              (c.represent b).val.2.solution.toFun = c.map b.val) →
            QuotientChartRealization (Selected a) X x z c.sectionMap c.region c.represent
              c.quotientChart →
            c.Realized (Selected a) X x z hn (selectedBranes G φ) δ gap := by
  obtain ⟨A, T, N, region, h1, h2, h3, h4, h5, h6, h7, ⟨hτ, hσ, C, Jc, Bc, hJc, hBc, hC, hCJ, -,
    hRow⟩, h8⟩ := exists_selectedNativeChart_realized G φ pair hH hRound degree κ hκ a hn X d₀
      x z u δ hδ hBoundary
  refine ⟨A, T, N, region, h1, h2, h3, h4, h5, h6, h7, ?_, h8⟩
  rintro ⟨hn', R, cutoff, hcutoff, hEnd⟩
  exact isFredholm_of_polygonEndModels G φ (labels) A u.onSide hn' R hcutoff T
    (harmonicPolygonSobolevData_valid d₀.val hn δ) hτ hσ C (fun w _ ↦ hC w) hJc hBc hCJ _ hRow hEnd

end JainFirst.Unconditional.Polygon.Chart
