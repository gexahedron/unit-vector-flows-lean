module

public import JainFirst.Unconditional.Polygon.Chart.NativeChartSelected
public import JainFirst.Unconditional.Polygon.Chart.CentreLocalization
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonChartGeometry
public import JainFirst.NativeInterface.PolygonValueTubeTransportSobolev
public import JainFirst.NativeInterface.V2.BlockSeedEndGeometry
public import JainFirst.NativeInterface.V2.GraphPolygonAffineNativeBodyRow
public import JainFirst.NativeInterface.V2.Application
import all JainFirst.Unconditional.Polygon.Chart.NativeChart
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-!
# The realized native chart of the selected geometry, up to the centre analysis

Package 1 of gate2-fredholm and the localization of conjuncts 14 and 15.

* `selectedBranes G φ`: the graph branes of the decorated labels (`graphBranes` of the
  decoration); their supports are the decorated labels (`selectedBranes_support`, conjunct 1).
* `nativePolygonChart_sobolevRealization`: conjunct 3 (`SobolevRealization` on the core) of a
  native polygon chart follows from the fixed-tube realization by inverse transport
  (`PolygonValueTube.transported_sobolevRealization`).
* `realized_of_parametricSection` (generic): for the slice `b ↦ sectionMap (a, b)` of a jointly
  smooth parametric section with the native pinning, brane supports and fixed-tube Sobolev
  realization, regularity at one zero `b₀` (Fredholm fixed-domain derivative with the degree
  parity, surjective full derivative) gives an open neighbourhood `V` of `b₀` such that every
  native chart on an open region inside `V` is realized as soon as its zero representatives and
  quotient chart satisfy conjuncts 12 and 13.
* `exists_selectedNativeChart_realized`: the same for the selected (block-seed) geometry at every
  native polygon on a normalized stable domain, with the actual chart data of the native local
  model; it also records the native body row of the fixed-domain derivative at the centre (the
  `hD` input of `graphPolygon_isFredholm_of_endModels`).

What remains for `PolygonChart.Realized` of these charts: at the centre, Fredholmness of the
fixed-domain derivative (C2, end models), its parity (C3), surjectivity (G2-E); conjuncts 12, 13
(gate2-close).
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

/-- The slice of a jointly smooth parametric map at a fixed parameter. -/
theorem contDiffOn_slice {Λ P F : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Λ) {f : Λ × P → F} {s : Set P} (h : ContDiffOn ℝ ∞ f (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun b ↦ f (a, b)) s :=
  h.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hb ↦ ⟨mem_univ _, hb⟩)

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

omit [FiniteDimensional ℝ E] in
/-- **Conjunct 3 by inverse transport.** -/
theorem nativePolygonChart_sobolevRealization (N : W × B → PolygonLp (V := E) S 4)
    (region : Set (W × B)) (hReg : region ⊆ T.region (Src).transportParameters)
    (branes : O → BraneData I M) (δ gap₀ : ℝ)
    (hfix : ∀ b ∈ T.core (Src).transportParameters,
      SobolevRealization (D.polygonData n X d₀.val) S δ gap₀ 4
        (branes ∘ FloerGeometry.sideLabels X) (T.map b.1) (T.frame b.1) F)
    (represent : {b // b ∈ region ∧ N b = 0} → D.Configurations X x z)
    (quotientChart : OpenPartialHomeomorph {b // N b = 0} (D.Moduli X x z))
    (c : PolygonChart D X x z 4)
    (hc : c = nativePolygonChart D hn X x z d₀ T N region represent quotientChart) :
    ∀ b ∈ c.core, SobolevRealization (D.polygonData n X c.reference) c.normData
      δ gap₀ 4 (branes ∘ FloerGeometry.sideLabels X)
      (fun w ↦ c.map b (c.transport b.2 w)) (c.frame b) c.planes := by
  subst hc
  rintro b ⟨hb, hbc⟩
  have hp : b.2 ∈ (Src).transportParameters := (hReg hb).2
  have hInv : LeftInvOn ((Src).discTransportInverse b.2) ((Src).discTransport b.2)
      d₀.val.surface := (harmonicNormalizedSource_transport_realized hn d₀ hp).2.1
  exact T.transported_sobolevRealization (D.polygonData n X d₀.val) _ b.1 hInv (hfix b hbc)

/-- **Realization of the native charts of a parametric section near a regular zero.** -/
theorem realized_of_parametricSection {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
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
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ)
    (hbranes : ∀ Y, (branes Y).support = L Y)
    (hfix : ∀ b ∈ T.core (Src).transportParameters,
      SobolevRealization (D.polygonData n X d₀.val) S δ (gap 0) 4
        (branes ∘ FloerGeometry.sideLabels X) (T.map b.1) (T.frame b.1) F)
    {b₀ : W × B} (hb₀ : b₀ ∈ region)
    (hFixed : ((fderiv ℝ (fun b ↦ sectionMap (a, b)) b₀).comp
      (ContinuousLinearMap.inl ℝ W B)).IsFredholm)
    (hParity : (((fderiv ℝ (fun b ↦ sectionMap (a, b)) b₀).comp
      (ContinuousLinearMap.inl ℝ W B)).index : ZMod 2) =
        (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) - D.degree (X 0) (X (Fin.last n)) z)
    (hSurj : Surjective (fderiv ℝ (fun b ↦ sectionMap (a, b)) b₀)) :
    ∃ V : Set (W × B), IsOpen V ∧ b₀ ∈ V ∧ V ⊆ region ∧
      ∀ region' : Set (W × B), IsOpen region' → region' ⊆ V →
      ∀ (represent : {b // b ∈ region' ∧ sectionMap (a, b) = 0} → D.Configurations X x z)
        (quotientChart : OpenPartialHomeomorph {b // sectionMap (a, b) = 0} (D.Moduli X x z))
        (c : PolygonChart D X x z 4),
        c = nativePolygonChart D hn X x z d₀ T (fun b ↦ sectionMap (a, b)) region' represent
          quotientChart →
        (∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
          (c.represent b).val.1 = c.domain b.val.2 ∧
          (c.represent b).val.2.solution.toFun = c.map b.val) →
        QuotientChartRealization D X x z c.sectionMap c.region c.represent c.quotientChart →
        c.Realized D X x z hn branes δ gap := by
  have hN : ContDiffOn ℝ ∞ (fun b ↦ sectionMap (a, b)) region := contDiffOn_slice a hSmooth
  obtain ⟨V, hV, hb₀V, hVr, hloc⟩ := derivativeRegularity_and_index_of_centre hn hOpen hN hb₀
    (fun i ↦ D.degree (X i.castSucc) (X i.succ) (x i)) (D.degree (X 0) (X (Fin.last n)) z)
    hFixed hParity hSurj
  refine ⟨V, hV, hb₀V, hVr, fun region' hO hsub represent quotientChart c hc hrep hquot ↦ ?_⟩
  have hsub' : region' ⊆ region := hsub.trans hVr
  have hcore := coreRealized_of_parametricSection D hn X x z d₀ T a sectionMap region' hO
    (hsub'.trans hReg) (hSmooth.mono (prod_mono subset_rfl hsub'))
    (fun b hb ↦ hPin b (hsub' hb)) hEnd represent quotientChart c hc
  have hsob := nativePolygonChart_sobolevRealization D hn X x z d₀ T _ region'
    (hsub'.trans hReg) branes δ (gap 0) hfix represent quotientChart c hc
  obtain ⟨hd, hidx⟩ := hloc region' hsub
  subst hc
  exact polygonChart_realized_of_core D hn X x z _ branes δ gap hcore hbranes hsob hrep hquot
    hd hidx

end Generic

variable {Λ V E : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **The selected branes**: the graph brane presentations of the decorated labels. -/
def selectedBranes (Y : Option V2.Label) :
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere) :=
  NativeInterface.V2.graphBranes G φ (V2.decoration Y)

/-- **Conjunct 1** for the selected branes. -/
theorem selectedBranes_support (Y : Option V2.Label) :
    (selectedBranes G φ Y).support = V2.decoratedLabels G Y :=
  NativeInterface.V2.graphBranes_support G φ (V2.decoration Y)

variable (pair : Option V2.Label → Option V2.Label →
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
/-- **The selected native chart, realized up to the centre analysis.** At every native polygon
`u` on a normalized stable domain, the native local model of the selected (block-seed) geometry
gives value tube `T`, section `N` and open region with: centre zero, smooth zeros that are native
polygons, the native body row of the fixed-domain derivative at the centre, and the following
realization statement. If the fixed-domain derivative at the centre is Fredholm with the degree
parity and the full derivative there is surjective, then there is an open neighbourhood `V` of the
centre such that every native chart on an open region inside `V`, whose zero representatives and
quotient chart satisfy conjuncts 12 and 13, satisfies `PolygonChart.Realized` with the selected
branes, the weight `δ` and any gaps above `δ` at the output. -/
theorem exists_selectedNativeChart_realized (hδ : 0 < δ)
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
      (EqOn ((Src).discTransport Center) id d₀.val.surface ∧
        EqOn ((Src).discTransportInverse Center) id d₀.val.surface ∧
        ∃ (C : ℂ → AlmostComplexStructure Fibre) (Jc Bc : ℂ → Fibre →L[ℝ] Fibre),
          ContDiffOn ℝ ∞ Jc d₀.val.surface ∧ ContDiffOn ℝ ∞ Bc d₀.val.surface ∧
          (∀ w, (GraphPolygonReferenceField.modelSymplecticForm u.toFun).Compatible (C w)) ∧
          EqOn (fun w ↦ (C w).toLinearMap.toContinuousLinearMap) Jc d₀.val.surface ∧
          (∀ w ∈ d₀.val.surface, Jc w * Jc w = -1) ∧
          ∀ v : Wₕ A, (((fderiv ℝ N (0, Center)).comp
              (ContinuousLinearMap.inl ℝ (Wₕ A) B)) v : ℂ → Fibre) =ᵐ[(Sₕ).measure]
            fun w ↦ PolygonBodyLocalization.nativeBodyJetRow
              (polygonPartnerCoordinates (Sₕ) d₀.val d₀.val ((Src).discTransport Center)
                ((Src).discTransportInverse Center) w) (Jc w) (Bc w) (v.val w)) ∧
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
  obtain ⟨A, j, T, base, r, χ, window, hTube, hNorm, hJet, hU, hr, hrT, hGuard, hχC, -, -,
    hWindow, hRegion, hCenter, hRegT, h₀, h₁, hH₁, hSmooth, -, hZero0, hPin, hZeros⟩ :=
    exists_graphPolygonSeed_localModel G φ pair hH hRound degree κ hκ a hn X d₀ x z u δ hδ hBoundary
  obtain ⟨hτ, hσ, -, C, Jc, Bc, hJc, hBc, hC, hCJ, -, -, hSq, hRow⟩ :=
    exists_graphPolygonAffine_center_nativeBodyRow G φ (labels) hn d₀ δ A pair (J₀) (hJ) degree X
      κ T hTube j hJet hU hr hGuard window hCenter h₀ h₁ hH₁ a χ hχC hWindow
  have hEnd : ∀ p : B, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      (Src).discTransport p ((((Selected a).polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((((Selected a).polygonData n X ((Src).domain p)).endChart i).toFun (s, t)) := by
    intro p
    obtain ⟨R, hR, h⟩ := blockFloerGeometry_harmonicSourceTransport_tail pair (J₀) (hJ) degree X
      hn d₀ p
    refine ⟨R, hR, fun i s t hst ↦ ?_⟩
    simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart] using h i s t hst
  obtain ⟨hS, hCyl⟩ := blockSeedParameterGeometry_harmonicSobolev pair (J₀) (hJ) degree (η) (hη) a
    X d₀.val hn δ
  obtain ⟨Cn, hCn, hNb⟩ := hNorm
  have hN := contDiffOn_slice a hSmooth
  refine ⟨A, T, _, _, hRegion, hCenter, hZero0, hRegT, hN, ?_,
    fun b hb h0 ↦ hZeros b hb a h0, ⟨hτ, hσ, C, Jc, Bc, hJc, hBc, hC, hCJ, hSq, hRow⟩, ?_⟩
  · intro w hw
    rw [hTube]
    exact A.tube_zero G φ (labels) hw
  intro gap hgap hF hP hSurj
  have hfix : ∀ b ∈ T.core (Src).transportParameters,
      SobolevRealization ((Selected a).polygonData n X d₀.val) (Sₕ) δ (gap 0) 4
        (selectedBranes G φ ∘ FloerGeometry.sideLabels X) (T.map b.1) (T.frame b.1)
        (planes A) := fun b hb ↦
    GraphPolygonReferenceField.polygonValueTube_sobolevRealization G φ (labels) A u.onSide hTube
      ((Selected a).polygonData n X d₀.val) ⟨by norm_num, by simp⟩ ⟨hδ, hgap⟩ hS hCyl hCn hNb hb
  exact realized_of_parametricSection (Selected a) hn X x z d₀ T a _ _ hRegion hRegT hSmooth
    (fun b hb ξ hξ hj ↦ hPin b hb ξ hξ hj a) hEnd (selectedBranes G φ) δ gap
    (selectedBranes_support G φ) hfix hCenter hF hP hSurj

end JainFirst.Unconditional.Polygon.Chart
