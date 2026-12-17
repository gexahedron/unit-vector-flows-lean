module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionNativeZero
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
public import JainFirst.Native.StripAnalysis.CRCoefficientCore

/-! Retain the actual spatial-coordinate coefficients of one original
continuation section before the existence theorem erases their finite readout.
Both the local-zero proof and the fixed-state Fredholm proof use the same
state, full Hilbert parameter, and weighted Sobolev completion. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis
open NativeInterface.V2.SpatialStripTube (coordinateWeakDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- All functions and exact equations refer to the displayed original
`S, Ψ, L` (in particular, not to an independently selected chart). -/
structure ContinuationSectionCoefficients
    (S : SpatialStripTube I (M := M) δ planes)
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : Λ) (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4) where
  background : Point →ᵇ Z
  domain : Set Z
  domain_open : IsOpen domain
  background_mem : background ∈ boundedCompositionDomain domain
  background_smooth : ContDiffOn ℝ ∞ (fun z ↦ background z) closedStrip
  principal : Λ × (Z × E) → E →L[ℝ] E
  zeroth : Λ × (Z × E) → E
  principal_smooth : ContDiffOn ℝ ∞ principal (univ ×ˢ (domain ×ˢ ball (0 : E) S.radius))
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth (univ ×ˢ (domain ×ˢ ball (0 : E) S.radius))
  principal_native : ∀ a z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    principal (a, background z, x) = S.continuationPrincipalInFrame (family.data a) z x
  zeroth_native : ∀ a z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    zeroth (a, background z, x) = S.continuationZerothResidualInFrame (family.data a) z x
  section_eq : Ψ =
    S.spatialRelativeSection background domain domain_open a₀ principal zeroth principal_smooth zeroth_smooth 1
  linearization_eq : L =
    S.spatialLinearization background domain domain_open (fun x ↦ principal (a₀, x))
      (fun x ↦ zeroth (a₀, x)) (contDiffOn_coeff_freeze a₀ principal_smooth)
      (contDiffOn_coeff_freeze a₀ zeroth_smooth)

namespace ContinuationSectionCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : HilbertParameters}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}
  (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)

def statePrincipal (z : Point) : E →L[ℝ] E :=
  C.principal (a₀, C.background z, 0)

def statePotential (z : Point) : E →L[ℝ] E :=
  fderiv ℝ (fun x : E ↦ C.zeroth (a₀, C.background z, x)) 0

theorem statePrincipal_smooth : ContDiffOn ℝ ∞ C.statePrincipal closedStrip :=
  C.principal_smooth.comp
    (contDiffOn_const.prodMk (C.background_smooth.prodMk contDiffOn_const))
    (fun z _ ↦ ⟨mem_univ _, C.background_mem (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩)

theorem statePotential_readout (z : Point) :
    C.statePotential z = (fderiv ℝ (fun p : Z × E ↦ C.zeroth (a₀, p)) (C.background z, 0)).comp
      (ContinuousLinearMap.inr ℝ Z E) := by
  let U := C.domain ×ˢ ball (0 : E) S.radius
  let F (p : Z × E) := C.zeroth (a₀, p)
  have hU : IsOpen U := C.domain_open.prod isOpen_ball
  have hx : (C.background z, (0 : E)) ∈ U :=
    ⟨C.background_mem (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_coeff_freeze a₀ C.zeroth_smooth
  have hd := ((hF.differentiableOn (by simp) _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hg : HasFDerivAt (fun x : E ↦ (C.background z, x)) (ContinuousLinearMap.inr ℝ Z E) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id 0)
  exact (hd.comp 0 hg).fderiv

theorem statePotential_smooth : ContDiffOn ℝ ∞ C.statePotential closedStrip := by
  let U := C.domain ×ˢ ball (0 : E) S.radius
  let F (p : Z × E) := C.zeroth (a₀, p)
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_coeff_freeze a₀ C.zeroth_smooth
  have hd := hF.fderiv_of_isOpen (m := ∞) (C.domain_open.prod isOpen_ball) (by simp)
  have h := (hd.comp (C.background_smooth.prodMk contDiffOn_const)
    (fun z _ ↦ ⟨C.background_mem (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ Z E))
  exact h.congr (fun z _ ↦ C.statePotential_readout z)

theorem exists_stateCoefficient_bound : ∃ B C₀ : ℝ, 0 ≤ B ∧ 0 ≤ C₀ ∧
    ∀ z, ‖C.statePrincipal z‖ ≤ B ∧ ‖C.statePotential z‖ ≤ C₀ := by
  let Q := closure (range C.background) ×ˢ ({0} : Set E)
  let U := C.domain ×ˢ ball (0 : E) S.radius
  let G (p : Z × E) := C.principal (a₀, p)
  let F (p : Z × E) := C.zeroth (a₀, p)
  have hQ : IsCompact Q := (C.background.isBounded_range.isCompact_closure).prod isCompact_singleton
  have hQU : Q ⊆ U := prod_mono C.background_mem (singleton_subset_iff.mpr (mem_ball_self S.radius_pos))
  have hG : ContDiffOn ℝ ∞ G U := contDiffOn_coeff_freeze a₀ C.principal_smooth
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_coeff_freeze a₀ C.zeroth_smooth
  have hd := hF.fderiv_of_isOpen (m := ∞) (C.domain_open.prod isOpen_ball) (by simp)
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (hG.continuousOn.mono hQU)
  obtain ⟨C₀, hC₀⟩ := hQ.exists_bound_of_continuousOn
    ((hd.continuousOn.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ Z E))).mono hQU)
  refine ⟨max 0 B, max 0 C₀, le_max_left _ _, le_max_left _ _, fun z ↦ ?_⟩
  have hz : (C.background z, (0 : E)) ∈ Q := ⟨subset_closure (mem_range_self z), mem_singleton _⟩
  refine ⟨(hB _ hz).trans (le_max_right _ _), ?_⟩
  rw [C.statePotential_readout]
  exact (hC₀ _ hz).trans (le_max_right _ _)

theorem stateLinearization_ae (b : StripW1p δ planes 4) :
    L b =ᵐ[ν] fun z ↦ (b.val z).2.1 + C.statePrincipal z (b.val z).2.2 + C.statePotential z (b.val z).1 := by
  have h := S.spatialLinearization_ae C.background C.domain C.domain_open
    (fun x ↦ C.principal (a₀, x)) (fun x ↦ C.zeroth (a₀, x))
    (contDiffOn_coeff_freeze a₀ C.principal_smooth)
    (contDiffOn_coeff_freeze a₀ C.zeroth_smooth) C.background_mem b
  have hl := DFunLike.congr_fun C.linearization_eq b
  filter_upwards [h] with z hz
  exact (congrArg (fun k : StripLp (E := E) 4 ↦ k z) hl).trans hz

include C in
theorem completed_zero_weakEquation
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (family.data a₀) lower upper input output) (hMap : S.map 0 = u.map)
    {b : StripW1p δ planes 4} (hb : b ∈ S.region) (a : Λ) (hZero : Ψ (b, a) = 0) :
    ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue b z
      coordinateWeakDerivative b z (1, 0) +
        S.continuationPrincipalInFrame (family.data a) z ξ (coordinateWeakDerivative b z (0, 1)) +
        S.continuationZerothResidualInFrame (family.data a) z ξ = 0 := by
  have hZ := (congrFun C.section_eq (b, a)).symm.trans hZero
  exact S.nativeContinuation_completed_zero_weakEquation family a₀ u hMap C.background
    C.domain C.domain_open C.principal C.zeroth C.principal_smooth C.zeroth_smooth C.background_mem
    C.principal_native C.zeroth_native hb a hZ

end ContinuationSectionCoefficients

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.completed_zero_weakEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationSectionCoefficients.completed_zero_weakEquation

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
