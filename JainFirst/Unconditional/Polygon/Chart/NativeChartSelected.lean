module

public import JainFirst.Unconditional.Polygon.Chart.NativeChart
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSeedLocalModel
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-!
# The native polygon chart of the selected geometry (packages C1c–C1e)

For the block-seed geometry `blockSeedParameterGeometry η hη (blockFloerGeometry pair J₀ hJ degree) a`
(the selected geometry `D⋆ a` is of this form, `Polygon.selectedGeometry_eq`), at every native
polygon `u` on a normalized stable domain `d₀`, the native local model
`JainFirst.Floer.V4.exists_graphPolygonSeed_localModel` gives a reference field, a value tube, a
section and an open region such that:

* the centre `(0, harmonicNormalizedSourceCenter hn d₀)` lies in the region, the section vanishes
  there, and the tube at zero is `u`;
* the region lies in the tube region over the transport parameters (`hrad` of gate2-lift);
* every zero in the region is smooth and is a genuine native polygon on its normalized domain;
* for **every** choice of zero representatives and quotient chart, `nativePolygonChart` built from
  these data satisfies all section and coordinate conjuncts of `PolygonChart.Realized`
  (`CoreRealized`).

The pair data enter only through the hypotheses of the native local model, kept as named
hypotheses (`hH`, `hRound`, `hBoundary`), so the theorem survives a change of the self-pair
structures.
-/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

namespace JainFirst.Unconditional.Polygon.Chart

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Generic

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n))) (d₀ : NormalizedDomain n)
  {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  (T : PolygonValueTube (I := I) (M := M) d₀.val S F 4)

local notation "Src" => harmonicNormalizedSource hn d₀
local notation "W" => PolygonW1p S d₀.val F 4
local notation "B" => (Fin (n - 2) → ℝ)

/-- The section and coordinate conjuncts for the slice `b ↦ sectionMap (a, b)` of a jointly
smooth parametric section. -/
theorem coreRealized_of_parametricSection {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (a : Λ) (sectionMap : Λ × (W × B) → PolygonLp (V := E) S 4) (region : Set (W × B))
    (hOpen : IsOpen region) (hReg : region ⊆ T.region (Src).transportParameters)
    (hSmooth : ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region))
    (hPin : ∀ b ∈ region, ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d₀.val.surface →
      (b.1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d₀.val ξ →
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.map b.1 ∘ (Src).discTransportInverse b.2)
          ((Src).domain b.2).surface ∧
        (sectionMap (a, b) : ℂ → E) =ᵐ[S.measure] fun w ↦ S.weight w •
          T.transportedFrame b.1 ((Src).discTransport b.2) ((Src).discTransportInverse b.2) w
            ((D.polygonData n X ((Src).domain b.2)).residualAlong
              (T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).discTransport b.2 w)
              (fderivWithin ℝ ((Src).discTransport b.2) d₀.val.surface w (S.first w))))
    (hEnd : ∀ p : B, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      (Src).discTransport p (((D.polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((D.polygonData n X ((Src).domain p)).endChart i).toFun (s, t))
    (represent : {b // b ∈ region ∧ sectionMap (a, b) = 0} → D.Configurations X x z)
    (quotientChart : OpenPartialHomeomorph {b // sectionMap (a, b) = 0} (D.Moduli X x z))
    (c : PolygonChart D X x z 4)
    (hc : c = nativePolygonChart D hn X x z d₀ T (fun b ↦ sectionMap (a, b)) region represent
      quotientChart) :
    CoreRealized D X x z c := by
  have hN : ContDiffOn ℝ ∞ (fun b ↦ sectionMap (a, b)) region :=
    hSmooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun b hb ↦ ⟨mem_univ _, hb⟩)
  exact nativePolygonChart_realized_core D hn X x z d₀ T (fun b ↦ sectionMap (a, b)) region hOpen
    hReg hN hPin hEnd represent quotientChart c hc

/-- Chart data from a jointly smooth parametric section with a zero at the native centre. -/
theorem exists_chartData_of_parametricSection {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (a : Λ) (sectionMap : Λ × (W × B) → PolygonLp (V := E) S 4)
    (region : Set (W × B)) (Z : W × B → Prop)
    (hOpen : IsOpen region) (hCenter : ((0 : W), harmonicNormalizedSourceCenter hn d₀) ∈ region)
    (hZero0 : sectionMap (a, ((0 : W), harmonicNormalizedSourceCenter hn d₀)) = 0)
    (hReg : region ⊆ T.region (Src).transportParameters)
    (hSmooth : ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region))
    (hPin : ∀ b ∈ region, ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d₀.val.surface →
      (b.1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d₀.val ξ →
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.map b.1 ∘ (Src).discTransportInverse b.2)
          ((Src).domain b.2).surface ∧
        (sectionMap (a, b) : ℂ → E) =ᵐ[S.measure] fun w ↦ S.weight w •
          T.transportedFrame b.1 ((Src).discTransport b.2) ((Src).discTransportInverse b.2) w
            ((D.polygonData n X ((Src).domain b.2)).residualAlong
              (T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).discTransport b.2 w)
              (fderivWithin ℝ ((Src).discTransport b.2) d₀.val.surface w (S.first w))))
    (hZeros : ∀ b ∈ region, sectionMap (a, b) = 0 → Z b)
    (hEnd : ∀ p : B, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      (Src).discTransport p (((D.polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((D.polygonData n X ((Src).domain p)).endChart i).toFun (s, t)) :
    ∃ (N : W × B → PolygonLp (V := E) S 4) (region' : Set (W × B)),
      IsOpen region' ∧ ((0 : W), harmonicNormalizedSourceCenter hn d₀) ∈ region' ∧
      N ((0 : W), harmonicNormalizedSourceCenter hn d₀) = 0 ∧
      region' ⊆ T.region (Src).transportParameters ∧ (∀ b ∈ region', N b = 0 → Z b) ∧
      ∀ (represent : {b // b ∈ region' ∧ N b = 0} → D.Configurations X x z)
        (quotientChart : OpenPartialHomeomorph {b // N b = 0} (D.Moduli X x z))
        (c : PolygonChart D X x z 4),
        c = nativePolygonChart D hn X x z d₀ T N region' represent quotientChart →
        CoreRealized D X x z c :=
  ⟨fun b ↦ sectionMap (a, b), region, hOpen, hCenter, hZero0, hReg, hZeros,
    fun represent quotientChart c hc ↦ coreRealized_of_parametricSection D hn X x z d₀ T a
      sectionMap region hOpen hReg hSmooth hPin hEnd represent quotientChart c hc⟩

end Generic

variable {Λ V E : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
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
/-- **Packages C1c–C1e for the selected geometry.** At a native polygon `u` on a normalized
stable domain, the native local model supplies the data of a native polygon chart whose
section and coordinate conjuncts of `PolygonChart.Realized` hold for every choice of zero
representatives and quotient chart; the centre is a zero, the tube at zero is `u`, and all zeros
in the region are native polygons. -/
theorem exists_selectedNativeChartData (hδ : 0 < δ)
    (hBoundary : ∀ a b t, t = 0 ∨ t = 1 →
      (pair a b).complexStructure.freezeSmooth t = (J₀)) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
      (N : (Wₕ A) × B → PolygonLp (V := Fibre) (Sₕ) 4) (region : Set ((Wₕ A) × B)),
      IsOpen region ∧ ((0 : Wₕ A), Center) ∈ region ∧ N (0, Center) = 0 ∧
      region ⊆ T.region (Src).transportParameters ∧
      (∀ w ∈ d₀.val.surface, T.tube (w, 0) = u.toFun w) ∧
      (∀ b ∈ region, N b = 0 → ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
        ∃ w : Floer.Polygon ((Selected a).polygonData n X ((Src).domain b.2))
          ((V2.decoratedLabels G) ∘ (labels)) ((Selected a).endPaths X x z),
          w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) ∧
      ∀ (represent : {b // b ∈ region ∧ N b = 0} → (Selected a).Configurations X x z)
        (quotientChart : OpenPartialHomeomorph {b // N b = 0} ((Selected a).Moduli X x z))
        (c : PolygonChart (Selected a) X x z 4),
        c = nativePolygonChart (Selected a) hn X x z d₀ T N region represent quotientChart →
        CoreRealized (Selected a) X x z c := by
  obtain ⟨A, j, T, base, r, χ, window, hTube, -, -, -, -, -, -, -, -, -, -, hRegion, hCenter,
    hRegT, h₀, h₁, hH₁, hSmooth, -, hZero0, hPin, hZeros⟩ :=
    exists_graphPolygonSeed_localModel G φ pair hH hRound degree κ hκ a hn X d₀ x z u δ hδ hBoundary
  have hEnd : ∀ p : B, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      (Src).discTransport p ((((Selected a).polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((((Selected a).polygonData n X ((Src).domain p)).endChart i).toFun (s, t)) := by
    intro p
    obtain ⟨R, hR, h⟩ := blockFloerGeometry_harmonicSourceTransport_tail pair (J₀) (hJ) degree X
      hn d₀ p
    refine ⟨R, hR, fun i s t hst ↦ ?_⟩
    simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart] using h i s t hst
  obtain ⟨N, region, h1, h2, h3, h4, h5, h6⟩ := exists_chartData_of_parametricSection
    (Selected a) hn X x z d₀ T a _ _ _ hRegion hCenter hZero0 hRegT hSmooth
    (fun b hb ξ hξ hj ↦ hPin b hb ξ hξ hj a) (fun b hb h0 ↦ hZeros b hb a h0) hEnd
  refine ⟨A, T, N, region, h1, h2, h3, h4, ?_, h5, h6⟩
  intro w hw
  rw [hTube]
  exact A.tube_zero G φ (labels) hw

end JainFirst.Unconditional.Polygon.Chart
