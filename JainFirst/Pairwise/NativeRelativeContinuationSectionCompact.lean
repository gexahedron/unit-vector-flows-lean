module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCore
public import JainFirst.Pairwise.NativeRelativeContinuationParameterFredholm
import all Mathlib.Basic.Real.Basic
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Completed sections of the same selected compact relative homotopy

The family is literally selectedCompactRelativeData, with the original
selected forward and reverse members. Its local common tails prove the
coefficient-freezing hypothesis rather than taking that analytic conclusion
as an input.

The physical tube, finite feature coefficients, their joint smoothness and
local native readbacks remain explicit chart inputs. This module does not
claim to construct them. In particular the existing fixed-structure
admissible-family coefficient constructor does not by itself construct the
parameter-dependent almost-complex structure of this relative homotopy.

The Fredholm statement restricts the SAME completed section to the real neck
parameter while holding its original Hilbert parameter fixed. It assumes
Fredholmness of the same frozen-state derivative; it neither asserts a
Fredholm operator with the entire infinite-dimensional parameter domain nor
a cylindrical index identification.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Equality of the actual Hamiltonian and structure on a collar gives
equality of the zeroth coefficient on every displacement in the same tube. -/
theorem continuationZerothResidualInFrame_eq_of_exactData
    (S : SpatialStripTube I (M := M) δ planes)
    {D D' : ContinuationData form} {A : StripData form} {C : Set ℝ}
    (hD : D.ExactOnStripData A C) (hD' : D'.ExactOnStripData A C)
    (z : ℝ × ℝ) (hz : z.1 ∈ C) (x : E) :
    S.continuationZerothResidualInFrame D z x =
      S.continuationZerothResidualInFrame D' z x := by
  classical
  by_cases hx : x ∈ ball 0 S.radius
  · have hJ := (hD.complexStructure _ hz z.2 (S.tube (z, x))).trans
      (hD'.complexStructure _ hz z.2 (S.tube (z, x))).symm
    have hH : (fun y ↦ D.hamiltonian (z, y)) =
        (fun y ↦ D'.hamiltonian (z, y)) :=
      funext fun y ↦ (hD.hamiltonian _ hz z.2 y).trans
        (hD'.hamiltonian _ hz z.2 y).symm
    simp only [continuationZerothResidualInFrame, dite_eq_left hx]
    rw [show (z.1, z.2) = z from Prod.eta z] at hJ
    rw [hJ, hH]
  · simp only [continuationZerothResidualInFrame, dite_eq_right hx]

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Analysis NativeInterface.V2 NativeRelativeContinuation Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × Λ
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- A finite neck neighborhood retains every original Hilbert parameter. -/
def compactNeckNeighborhood (T₀ : ℝ) : Set Parameter :=
  Prod.fst ⁻¹' Ioo (T₀ - 1) (T₀ + 1)

theorem compactNeckNeighborhood_mem_nhds (p₀ : Parameter) :
    compactNeckNeighborhood p₀.1 ∈ 𝓝 p₀ := by
  apply (isOpen_Ioo.preimage continuous_fst).mem_nhds
  change p₀.1 ∈ Ioo (p₀.1 - 1) (p₀.1 + 1)
  constructor <;> linarith

theorem mem_sourceTails_of_le_abs {R s : ℝ} (h : R ≤ |s|) :
    s ∈ sourceTails R := by
  by_cases hs : 0 ≤ s
  · apply Or.inr
    change R ≤ s
    simpa only [abs_of_nonneg hs] using h
  · apply Or.inl
    change s ≤ -R
    rw [abs_of_neg (lt_of_not_ge hs)] at h
    linarith

variable {Edge : Type} [Fintype Edge]
local notation "TargetOf(" e ")" => (Dart e → UnitSphere)
local notation "ModelOf(" e ")" => sphereProductModel (Dart e)
local notation "FibreOf(" e ")" => (Dart e → EuclideanSpace ℝ (Fin 2))
local notation "TargetLpOf(" e ")" => StripLp (E := FibreOf(e)) 4

private instance compactSectionManifold (Edge : Type) [Fintype Edge] :
    IsManifold (sphereProductModel (Dart Edge)) ∞ (Dart Edge → UnitSphere) := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  let : IsManifold (𝓡 2) ω UnitSphere :=
    EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
  let hSphere : IsManifold (𝓡 2) ∞ UnitSphere :=
    IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
  let : ∀ _ : Dart Edge, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ hSphere
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart Edge ↦ 𝓡 2) (M := fun _ : Dart Edge ↦ UnitSphere)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A) (bf br : Λ)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ FibreOf(Edge)}
  (S : SpatialStripTube ModelOf(Edge) (M := TargetOf(Edge)) δ planes) (p₀ : Parameter)
  {lower upper : ChordInterval → Set TargetOf(Edge)}
  {input output : C(ChordInterval, TargetOf(Edge))}
  (u : ContinuationStrip
    (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) lower upper input output)
  (hMap : S.map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Parameter × (Z × FibreOf(Edge)) → FibreOf(Edge) →L[ℝ] FibreOf(Edge))
  (F : Parameter × (Z × FibreOf(Edge)) → FibreOf(Edge))
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : FibreOf(Edge)) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : FibreOf(Edge)) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (hGnative : ∀ p ∈ compactNeckNeighborhood p₀.1,
    ∀ z ∈ openStrip, ∀ x ∈ ball (0 : FibreOf(Edge)) S.radius,
      G (p, background z, x) = S.continuationPrincipalInFrame
        (selectedCompactRelativeData Qf Qr bf br p.1 p.2) z x)
  (hFnative : ∀ p ∈ compactNeckNeighborhood p₀.1,
    ∀ z ∈ openStrip, ∀ x ∈ ball (0 : FibreOf(Edge)) S.radius,
      F (p, background z, x) = S.continuationZerothResidualInFrame
        (selectedCompactRelativeData Qf Qr bf br p.1 p.2) z x)

local notation "W" => StripW1p δ planes 4

include hFnative in
omit [NormedSpace ℝ Z] [ProperSpace Z] in
/-- The freezing obligation follows from the actual original family tails
and local native readback, simultaneously at all displaced states. -/
theorem compact_coefficient_freeze :
    ∀ p ∈ compactNeckNeighborhood p₀.1, ∀ z ∈ openStrip,
      |p₀.1| + 2 ≤ |z.1| → ∀ x ∈ ball (0 : FibreOf(Edge)) S.radius,
      F (p, background z, x) = F (p₀, background z, x) := by
  intro p hp z hz hfar x hx
  have hp₀ : p₀ ∈ compactNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
  rw [hFnative p hp z hz x hx, hFnative p₀ hp₀ z hz x hx]
  exact S.continuationZerothResidualInFrame_eq_of_exactData
    (compact_exact_local_tails Qf Qr bf br p₀.1 hp p.2)
    (compact_exact_local_tails Qf Qr bf br p₀.1 hp₀ p₀.2)
    z (mem_sourceTails_of_le_abs hfar) x

include u hMap hBg hGnative hFnative in
/-- The same selected compact family is realized on the original completed
tube in a full geometric/Hilbert parameter neighborhood. The common support
condition is proved from its original data, and is absent from the inputs. -/
theorem compact_section_realizes :
    let Ψ := S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 2)
    let L := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Parameter)) ∧
    HasFDerivAt (fun b ↦ Ψ (b, p₀)) L 0 ∧
    (∀ b ∈ S.core, ∀ p ∈ compactNeckNeighborhood p₀.1,
      ContMDiffOn 𝓘(ℝ, Point) ModelOf(Edge) ∞ (stripMap (S.map b)) Floer.closedStrip ∧
      Ψ (b, p) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual
          (selectedCompactRelativeData Qf Qr bf br p.1 p.2) (S.map b) z)) ∧
    (∀ b : W, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + G (p₀, background z, 0) (b.val z).2.2 +
        fderiv ℝ (fun x : FibreOf(Edge) ↦ F (p₀, background z, x)) 0 (b.val z).1) ∧
    (∃ dParam : Parameter →L[ℝ] TargetLpOf(Edge),
      HasFDerivAt (fun p ↦ Ψ (0, p)) dParam p₀ ∧
      ∀ p : Parameter, dParam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q ↦ (S.frame 0 z : FibreOf(Edge) ≃L[ℝ] FibreOf(Edge))
          (continuationNativeResidual
            (selectedCompactRelativeData Qf Qr bf br q.1 q.2) (S.map 0) z)) p₀ p) := by
  exact S.nativeRelativeContinuation_section_realizes
    (fun p : Parameter ↦ selectedCompactRelativeData Qf Qr bf br p.1 p.2)
    p₀ u hMap background U hU G F hG hF hBg
    (compactNeckNeighborhood p₀.1) (compactNeckNeighborhood_mem_nhds p₀)
    hGnative hFnative (|p₀.1| + 2)
    (compact_coefficient_freeze Qf Qr bf br S p₀ background F hFnative)

include u hMap hBg hGnative hFnative in
/-- The state operator used in the compact Fredholm hypothesis is the
literal native coefficient operator of the same selected center datum. -/
theorem compact_stateDerivative_native :
    let L := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    ∀ b : W, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 +
        S.continuationPrincipalInFrame
          (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z 0 (b.val z).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame
          (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z) 0 (b.val z).1 := by
  dsimp only
  obtain ⟨_, _, _, hState, _⟩ :=
    compact_section_realizes Qf Qr bf br S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  have hp₀ : p₀ ∈ compactNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
  intro b
  filter_upwards [hState b,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
  have hFnear : (fun x ↦ F (p₀, background z, x)) =ᶠ[𝓝 (0 : FibreOf(Edge))]
      S.continuationZerothResidualInFrame
        (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2) z := by
    filter_upwards [isOpen_ball.mem_nhds
      (mem_ball_self S.radius_pos : (0 : FibreOf(Edge)) ∈ ball 0 S.radius)] with x hx
    exact hFnative p₀ hp₀ z hz x hx
  rwa [hGnative p₀ hp₀ z hz 0 (mem_ball_self S.radius_pos), hFnear.fderiv_eq] at hFormula

include u hMap hBg hGnative hFnative in
/-- The derivative of the literal selected compact relative section,
including the geometric neck direction, at its unchanged native zero. -/
theorem compact_section_jointAtCenter :
    let Ψ := S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 2)
    let L := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    Ψ (0, p₀) = 0 ∧
    ∃ Bparam : Parameter →L[ℝ] TargetLpOf(Edge),
      HasFDerivAt Ψ (L.coprod Bparam) (0, p₀) ∧
      ∀ p : Parameter, Bparam p =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q ↦ (S.frame 0 z : FibreOf(Edge) ≃L[ℝ] FibreOf(Edge))
          (continuationNativeResidual
            (selectedCompactRelativeData Qf Qr bf br q.1 q.2) (S.map 0) z)) p₀ p := by
  exact S.nativeRelativeContinuation_section_jointAtCenter
    (fun p : Parameter ↦ selectedCompactRelativeData Qf Qr bf br p.1 p.2)
    p₀ u hMap background U hU G F hG hF hBg
    (compactNeckNeighborhood p₀.1) (compactNeckNeighborhood_mem_nhds p₀)
    hGnative hFnative (|p₀.1| + 2)
    (compact_coefficient_freeze Qf Qr bf br S p₀ background F hFnative)

include u hMap hBg hGnative hFnative in
/-- Holding the same original Hilbert parameter fixed gives the exact
state-plus-neck differential of the SAME section. Its parameter column is
the real-neck restriction of the already identified full derivative. -/
theorem compact_geometric_hasFDerivAt :
    let Ψ := S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 2)
    let L := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    ∃ Bparam : Parameter →L[ℝ] TargetLpOf(Edge),
      HasFDerivAt Ψ (L.coprod Bparam) (0, p₀) ∧
      HasFDerivAt (fun q : W × ℝ ↦ Ψ (q.1, (q.2, p₀.2)))
        (L.coprod (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ Λ))) (0, p₀.1) ∧
      ∀ r : ℝ, Bparam (r, 0) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun q ↦ (S.frame 0 z : FibreOf(Edge) ≃L[ℝ] FibreOf(Edge))
          (continuationNativeResidual
            (selectedCompactRelativeData Qf Qr bf br q.1 q.2) (S.map 0) z)) p₀ (r, 0) := by
  dsimp only
  let Ψ := S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 2)
  let L := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
    (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
  obtain ⟨_, Bparam, hB, hBformula⟩ :=
    compact_section_jointAtCenter Qf Qr bf br S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  have hB' : HasFDerivAt Ψ (L.coprod Bparam) (0, p₀) := hB
  let ι : W × ℝ →L[ℝ] W × Parameter :=
    (ContinuousLinearMap.fst ℝ W ℝ).prod
      ((ContinuousLinearMap.inl ℝ ℝ Λ).comp (ContinuousLinearMap.snd ℝ W ℝ))
  have hι : HasFDerivAt (fun q : W × ℝ ↦ (q.1, (q.2, p₀.2))) ι (0, p₀.1) := by
    simpa [ι] using ((ι.hasFDerivAt (x := (0, p₀.1))).add_const ((0 : W), (0, p₀.2)))
  have he : (L.coprod Bparam).comp ι =
      L.coprod (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ Λ)) := by
    apply ContinuousLinearMap.ext
    intro q
    simp [ι]
  refine ⟨Bparam, hB', ?_, fun r ↦ hBformula (r,0)⟩
  have h : HasFDerivAt (fun q : W × ℝ ↦ Ψ (q.1, (q.2, p₀.2)))
      ((L.coprod Bparam).comp ι) (0, p₀.1) := hB'.comp (0, p₀.1) hι
  exact he ▸ h

include u hMap hBg hGnative hFnative in
/-- The original selected compact section, restricted only by holding its
Hilbert perturbation fixed, has a Fredholm state-plus-neck derivative whenever
its unchanged frozen-state derivative is Fredholm. -/
theorem compact_geometricDerivative_isFredholm
    (hL : (S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).IsFredholm) :
    let Ψ := S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 2)
    (fderiv ℝ (fun q : W × ℝ ↦ Ψ (q.1, (q.2, p₀.2))) (0, p₀.1)).IsFredholm := by
  dsimp only
  obtain ⟨Bparam, _, hgeom, _⟩ :=
    compact_geometric_hasFDerivAt Qf Qr bf br S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  rw [hgeom.fderiv]
  exact hL.coprod_of_finiteDimensional (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ Λ))


include u hMap hBg hGnative hFnative in
/-- The exact state-plus-neck derivative of the same selected section has
the same state index plus one. This is an operator formula; it does not
supply the separate geometric Maslov or cylindrical-index attachment. -/
theorem compact_geometricDerivative_index
    (hL : (S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).IsFredholm) :
    let Ψ := S.spatialRelativeSection background U hU p₀ G F hG hF (|p₀.1| + 2)
    let L := S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x)) (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)
    (fderiv ℝ (fun q : W × ℝ ↦ Ψ (q.1, (q.2, p₀.2))) (0, p₀.1)).index =
      L.index + 1 := by
  dsimp only
  obtain ⟨Bparam, _, hgeom, _⟩ :=
    compact_geometric_hasFDerivAt Qf Qr bf br S p₀ u hMap background U hU G F hG hF
      hBg hGnative hFnative
  rw [hgeom.fderiv]
  have := hL.finite_ker
  have := hL.finite_coker
  simpa using
    (S.spatialLinearization background U hU (fun x ↦ G (p₀, x))
      (fun x ↦ F (p₀, x))
      (contDiffOn_coeff_freeze p₀ hG) (contDiffOn_coeff_freeze p₀ hF)).index_coprod
        (Bparam.comp (ContinuousLinearMap.inl ℝ ℝ Λ))

end JainFirst.Pairwise.NativeRelativeContinuationSection
