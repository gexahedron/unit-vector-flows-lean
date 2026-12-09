module

public import JainFirst.Unconditional.Polygon.Chart.GenericSeed
public import JainFirst.Unconditional.Polygon.Chart.SelectedRealized
public import JainFirst.Unconditional.Polygon.Spec.SelectedSeed
public import JainFirst.Floer.V5.Native.GraphPolygonAffineCenteredUniversal
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.NativeInterface.V2.Application

/-!
# The universal chart of the selected seed family at a native polygon (G2-E, selected part)

For the selected seed coefficients (`Polygon.selectedSeedCoefficient E` on the `ℓ¹` parameter space
`V5.Native.HamiltonianSeedParameters`), the native local model at a native polygon `u` of the
parameter `a` (normalized stable domain) is a jointly `C^∞` parametric section
`sectionMap : Λ × (W × B) → L⁴` whose slices at **every** parameter are pinned to the actual
residual of that parameter's geometry and whose regional zeros are native polygons of that
parameter's geometry. `exists_selectedUniversalChart` adds: if the fixed-domain derivative at the
centre `(a, (0, Center))` is Fredholm (package C2), then on an open neighbourhood `U` of the centre
in `Λ × (W × B)` the joint (universal) derivative is surjective (seed density and own-arity
reading: `selectedSeedField_dense`, `selectedSeedCoefficient_single`, through
`surjective_graphPolygonAffineSection_joint_of_fredholm`), and the state and fixed-domain
derivatives are Fredholm with the centre's indices.

With `dense_regularParameters_of_universal` this gives one generic parameter for any countable
family of such universal charts; the countable coverage of all universal solutions by such charts
is the remaining input (see `research/agents/gate2/STATE.md`).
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

local instance fourThirds_atLeastOne : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3)) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

private theorem four_eq_ofReal : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num

local instance fourThirds_conjugate_four : (ENNReal.ofReal (4 / 3)).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff]
  rw [four_eq_ofReal, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  norm_num

/-- The native polygon completions are second countable (separable measure, finite exponent); this
is the state-space hypothesis of `dense_regularParameters_of_universal`. -/
theorem polygonW1p_secondCountableTopology {n : ℕ} {S : SobolevData} {d : Domain n}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : Fin (n + 1) → ℂ → Submodule ℝ V} :
    SecondCountableTopology (PolygonW1p S d F 4) := by
  have : Fact ((4 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  have : IsSeparable S.measure := by
    unfold SobolevData.measure
    infer_instance
  have : TopologicalSpace.SeparableSpace (V × V × V) := inferInstance
  have : SecondCountableTopology (Lp (V × V × V) 4 S.measure) := Lp.SecondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- Universal regularity near the centre of a jointly smooth parametric section whose joint
derivative at the centre is surjective as soon as the state derivative there is Fredholm. -/
theorem universal_of_parametricSection {P W B F : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a : P) (sectionMap : P × (W × B) → F) (region : Set (W × B)) (hRegion : IsOpen region)
    {c : W × B} (hc : c ∈ region) (hSmooth : ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region))
    (hjoint : (fderiv ℝ (fun b ↦ sectionMap (a, b)) c).IsFredholm →
      Surjective (fderiv ℝ sectionMap (a, c))) :
    (((fderiv ℝ sectionMap (a, c)).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
        (ContinuousLinearMap.inl ℝ W B)).IsFredholm →
      ∃ U : Set (P × (W × B)), IsOpen U ∧ (a, c) ∈ U ∧ U ⊆ univ ×ˢ region ∧ ∀ y ∈ U,
        ContDiffAt ℝ ∞ sectionMap y ∧ Surjective (fderiv ℝ sectionMap y) ∧
        ((fderiv ℝ sectionMap y).comp (ContinuousLinearMap.inr ℝ P (W × B))).IsFredholm ∧
        ((fderiv ℝ sectionMap y).comp (ContinuousLinearMap.inr ℝ P (W × B))).index =
          ((fderiv ℝ sectionMap (a, c)).comp (ContinuousLinearMap.inr ℝ P (W × B))).index ∧
        (((fderiv ℝ sectionMap y).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
          (ContinuousLinearMap.inl ℝ W B)).IsFredholm ∧
        (((fderiv ℝ sectionMap y).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
          (ContinuousLinearMap.inl ℝ W B)).index =
        (((fderiv ℝ sectionMap (a, c)).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
          (ContinuousLinearMap.inl ℝ W B)).index := by
  intro hFixed
  have : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  have hzU : (a, c) ∈ (univ : Set P) ×ˢ region := ⟨mem_univ _, hc⟩
  have hOpenU : IsOpen ((univ : Set P) ×ˢ region) := isOpen_univ.prod hRegion
  have hd := ((hSmooth _ hzU).contDiffAt (hOpenU.mem_nhds hzU)).differentiableAt (by simp)
  have hFull : (fderiv ℝ (fun b ↦ sectionMap (a, b)) c).IsFredholm := by
    rw [fderiv_slice_eq hd]
    have h := (PolygonFredholm.fredholm_index_with_parameters _
      (((fderiv ℝ sectionMap (a, c)).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
        (ContinuousLinearMap.inr ℝ W B)) hFixed).1
    rwa [coprod_comp_inl_inr] at h
  exact exists_open_universal_of_centre hOpenU hSmooth hzU hFixed (hjoint hFull)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (pair : Option V2.Label → Option V2.Label →
    StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (degree : ∀ X Y, HamiltonianChord (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) → ZMod 2)
  (a : V5.Native.HamiltonianSeedParameters) {n : ℕ} (hn : 2 ≤ n)
  (X : Fin (n + 1) → Option V2.Label) (d₀ : NormalizedDomain n)

local notation "Λ" => V5.Native.HamiltonianSeedParameters

variable (x : ∀ i : Fin n,
    (blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X i.castSucc) (X i.succ))
  (z : (blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).Generators
      (X 0) (X (Fin.last n)))
  (u : Floer.Polygon
    ((blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).polygonData n X
          (Subtype.val d₀))
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
    ((blockSeedParameterGeometry (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
      (blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E))
      (blockFloerGeometry pair (potentialProductStructure (Dart E))
        (Native.Slice.Block.productStructure_compatible (Dart E)) degree) a).endPaths X x z))

variable (δ : ℝ)

local notation "Dt" => Dart E
local notation "Iₛ" => sphereProductModel Dt
local notation "J₀" => potentialProductStructure Dt
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "η" => (fun r y w q ↦ (Polygon.selectedSeedCoefficient E) r w q y)
local notation "hη" => blockSeedParameterCoefficients_smooth_of_CLM (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E)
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
/-- **The selected universal chart at a native polygon.** -/
theorem exists_selectedUniversalChart (hδ : 0 < δ)
    (hBoundary : ∀ a b t, t = 0 ∨ t = 1 →
      (pair a b).complexStructure.freezeSmooth t = (J₀)) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
      (sectionMap : Λ × ((Wₕ A) × B) → PolygonLp (V := Fibre) (Sₕ) 4)
      (region : Set ((Wₕ A) × B)),
      IsOpen region ∧ ((0 : Wₕ A), Center) ∈ region ∧
      region ⊆ T.region (Src).transportParameters ∧
      ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region) ∧ sectionMap (a, ((0 : Wₕ A), Center)) = 0 ∧
      (∀ w ∈ d₀.val.surface, T.tube (w, 0) = u.toFun w) ∧
      (∀ b ∈ region, ∀ ξ : ℂ → Fibre, ContDiffOn ℝ ∞ ξ d₀.val.surface →
        (b.1.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(Sₕ).measure] weightedJet (Sₕ) d₀.val ξ →
        ∀ param : Λ,
          ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (T.map b.1 ∘ (Src).discTransportInverse b.2)
            ((Src).domain b.2).surface ∧
          (sectionMap (param, b) : ℂ → Fibre) =ᵐ[(Sₕ).measure] fun w ↦ (Sₕ).weight w •
            T.transportedFrame b.1 ((Src).discTransport b.2) ((Src).discTransportInverse b.2) w
              (((Selected param).polygonData n X ((Src).domain b.2)).residualAlong
                (T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).discTransport b.2 w)
                (fderivWithin ℝ ((Src).discTransport b.2) d₀.val.surface w ((Sₕ).first w)))) ∧
      (∀ b ∈ region, ∀ param : Λ, sectionMap (param, b) = 0 →
        ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
        ∃ w : Floer.Polygon ((Selected param).polygonData n X ((Src).domain b.2))
          ((V2.decoratedLabels G) ∘ (labels)) ((Selected a).endPaths X x z),
          w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) ∧
      ((((fderiv ℝ sectionMap (a, ((0 : Wₕ A), Center))).comp
          (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).comp
          (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm →
        ∃ U : Set (Λ × ((Wₕ A) × B)), IsOpen U ∧ (a, ((0 : Wₕ A), Center)) ∈ U ∧
          U ⊆ univ ×ˢ region ∧ ∀ y ∈ U,
            ContDiffAt ℝ ∞ sectionMap y ∧ Surjective (fderiv ℝ sectionMap y) ∧
            ((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).IsFredholm ∧
            ((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).index =
              ((fderiv ℝ sectionMap (a, ((0 : Wₕ A), Center))).comp
                (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).index ∧
            (((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).comp
              (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm ∧
            (((fderiv ℝ sectionMap y).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).comp
              (ContinuousLinearMap.inl ℝ (Wₕ A) B)).index =
            (((fderiv ℝ sectionMap (a, ((0 : Wₕ A), Center))).comp
              (ContinuousLinearMap.inr ℝ Λ ((Wₕ A) × B))).comp
              (ContinuousLinearMap.inl ℝ (Wₕ A) B)).index) := by
  obtain ⟨A, j, T, base, r, χ, window, hTube, -, hJet, hU, hr, hrT, hGuard, hχC, -, -,
    hWindow, hRegion, hCenter, hRegT, h₀, h₁, hH₁, hSmooth, hMark, hZero0, hPin, hZeros⟩ :=
    exists_graphPolygonSeed_localModel G φ pair hH hRound degree (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u δ hδ hBoundary
  refine ⟨A, T, _, _, hRegion, hCenter, hRegT, hSmooth, hZero0, ?_, hPin, hZeros, ?_⟩
  swap
  · refine universal_of_parametricSection a _ _ hRegion hCenter hSmooth (fun hFull ↦ ?_)
    exact V5.Native.surjective_graphPolygonAffineSection_joint_of_fredholm G φ (labels) hn d₀
        δ A pair (J₀) (hJ) degree X (q := ENNReal.ofReal (4 / 3)) T (Polygon.selectedSeedCoefficient E) (Polygon.selectedSeedCoefficient_smooth E) hTube u.smooth j hJet hU hr
        hGuard window χ hχC hWindow hCenter h₀ h₁ hH₁ (Polygon.selectedSeedField E)
        (Polygon.selectedSeedWeight E) (Polygon.selectedSeedWeight_pos E)
        (Polygon.selectedSeedField_dense E) (Polygon.selectedSeedCoefficient_single E)
        (by norm_num) (by norm_num) (by norm_num) (by simp) a hMark hFull
  intro w hw
  rw [hTube]
  exact A.tube_zero G φ (labels) hw


include hH hRound x z in
/-- **The universal chart realizes native charts at every parameter.** The local model at a native
polygon `u` of the parameter `a` serves every parameter `a'` of the selected seed family: at any
point `b₀` of the region where the slice `b ↦ sectionMap (a', b)` has Fredholm fixed-domain
derivative with the degree parity of `D⋆ a'` and surjective derivative, every native chart of
`D⋆ a'` on a small open region around `b₀` whose representatives and quotient chart satisfy
conjuncts 12 and 13 is realized (`PolygonChart.Realized`). With
`dense_regularParameters_of_universal` this is the bridge from one generic `a⋆` to the orbit law. -/
theorem exists_selectedUniversalChart_realized (hδ : 0 < δ)
    (hBoundary : ∀ a b t, t = 0 ∨ t = 1 →
      (pair a b).complexStructure.freezeSmooth t = (J₀)) :
    ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
      (T : PolygonValueTube (I := Iₛ) (M := Dt → UnitSphere) d₀.val (Sₕ) (planes A) 4)
      (sectionMap : Λ × ((Wₕ A) × B) → PolygonLp (V := Fibre) (Sₕ) 4)
      (region : Set ((Wₕ A) × B)),
      IsOpen region ∧ ((0 : Wₕ A), Center) ∈ region ∧
      region ⊆ T.region (Src).transportParameters ∧
      ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region) ∧ sectionMap (a, ((0 : Wₕ A), Center)) = 0 ∧
      (∀ w ∈ d₀.val.surface, T.tube (w, 0) = u.toFun w) ∧
      (∀ b ∈ region, ∀ param : Λ, sectionMap (param, b) = 0 →
        ContDiffOn ℝ ∞ (T.valueAt b.1) d₀.val.surface ∧
        ∃ w : Floer.Polygon ((Selected param).polygonData n X ((Src).domain b.2))
          ((V2.decoratedLabels G) ∘ (labels)) ((Selected a).endPaths X x z),
          w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) ∧
      ∀ (a' : Λ) (x' : ∀ i : Fin n, (Selected a').Generators (X i.castSucc) (X i.succ))
        (z' : (Selected a').Generators (X 0) (X (Fin.last n)))
        (gap : Fin (n + 1) → ℝ), δ < gap 0 → ∀ b₀ ∈ region,
        ((fderiv ℝ (fun b ↦ sectionMap (a', b)) b₀).comp
          (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm →
        ((((fderiv ℝ (fun b ↦ sectionMap (a', b)) b₀).comp
            (ContinuousLinearMap.inl ℝ (Wₕ A) B)).index : ZMod 2) =
          (∑ i, (Selected a').degree (X i.castSucc) (X i.succ) (x' i)) -
            (Selected a').degree (X 0) (X (Fin.last n)) z') →
        Surjective (fderiv ℝ (fun b ↦ sectionMap (a', b)) b₀) →
        ∃ Vc : Set ((Wₕ A) × B), IsOpen Vc ∧ b₀ ∈ Vc ∧ Vc ⊆ region ∧
          ∀ region' : Set ((Wₕ A) × B), IsOpen region' → region' ⊆ Vc →
          ∀ (represent : {b // b ∈ region' ∧ sectionMap (a', b) = 0} →
              (Selected a').Configurations X x' z')
            (quotientChart : OpenPartialHomeomorph {b // sectionMap (a', b) = 0}
              ((Selected a').Moduli X x' z'))
            (c : PolygonChart (Selected a') X x' z' 4),
            c = nativePolygonChart (Selected a') hn X x' z' d₀ T (fun b ↦ sectionMap (a', b))
              region' represent quotientChart →
            (∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
              (c.represent b).val.1 = c.domain b.val.2 ∧
              (c.represent b).val.2.solution.toFun = c.map b.val) →
            QuotientChartRealization (Selected a') X x' z' c.sectionMap c.region c.represent
              c.quotientChart →
            c.Realized (Selected a') X x' z' hn (selectedBranes G φ) δ gap := by
  obtain ⟨A, j, T, base, r, χ, window, hTube, hNorm, hJet, hU, hr, hrT, hGuard, hχC, -, -,
    hWindow, hRegion, hCenter, hRegT, h₀, h₁, hH₁, hSmooth, -, hZero0, hPin, hZeros⟩ :=
    exists_graphPolygonSeed_localModel G φ pair hH hRound degree (Polygon.selectedSeedCoefficient E)
      (Polygon.selectedSeedCoefficient_smooth E) a hn X d₀ x z u δ hδ hBoundary
  obtain ⟨Cn, hCn, hNb⟩ := hNorm
  refine ⟨A, T, _, _, hRegion, hCenter, hRegT, hSmooth, hZero0, ?_, hZeros, ?_⟩
  · intro w hw
    rw [hTube]
    exact A.tube_zero G φ (labels) hw
  intro a' x' z' gap hgap b₀ hb₀ hF hP hS
  have hEnd : ∀ p : B, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      (Src).discTransport p ((((Selected a').polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((((Selected a').polygonData n X ((Src).domain p)).endChart i).toFun (s, t)) := by
    intro p
    obtain ⟨R, hR, h⟩ := blockFloerGeometry_harmonicSourceTransport_tail pair (J₀) (hJ) degree X
      hn d₀ p
    refine ⟨R, hR, fun i s t hst ↦ ?_⟩
    simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart] using h i s t hst
  obtain ⟨hSv, hCyl⟩ := blockSeedParameterGeometry_harmonicSobolev pair (J₀) (hJ) degree (η) (hη)
    a' X d₀.val hn δ
  have hfix : ∀ b ∈ T.core (Src).transportParameters,
      SobolevRealization ((Selected a').polygonData n X d₀.val) (Sₕ) δ (gap 0) 4
        (selectedBranes G φ ∘ FloerGeometry.sideLabels X) (T.map b.1) (T.frame b.1)
        (planes A) := fun b hb ↦
    GraphPolygonReferenceField.polygonValueTube_sobolevRealization G φ (labels) A u.onSide hTube
      ((Selected a').polygonData n X d₀.val) ⟨by norm_num, by simp⟩ ⟨hδ, hgap⟩ hSv hCyl hCn hNb hb
  exact realized_of_parametricSection (Selected a') hn X x' z' d₀ T a' _ _ hRegion hRegT hSmooth
    (fun b hb ξ hξ hj ↦ hPin b hb ξ hξ hj a') hEnd (selectedBranes G φ) δ gap
    (selectedBranes_support G φ) hfix hb₀ hF hP hS

end JainFirst.Unconditional.Polygon.Chart
