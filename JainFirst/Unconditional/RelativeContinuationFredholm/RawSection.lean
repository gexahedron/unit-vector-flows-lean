module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedGlobal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCoreModel
public import JainFirst.Native.StripAnalysis.CRCoefficientCore
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Fredholmness on a retained spatial completion from its actual signed ends

The coefficient packet below is attached to one supplied spatial tube.
It does not require the datum to be an admissible one-way continuation
with transitions at zero and one. In particular it can be used for a
relative homotopy whose two transition windows move with its neck.

The theorem identifies the literal nonlinear state derivative with the
weighted native jet operator and applies the existing parametrix using
the supplied actual signed ends. The zeroth coefficient need not decay
to zero; its full asymptotic potential is retained in each signed model.
No new tube, chart, datum, weight, or coefficient is chosen.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (E →L[ℝ] E)
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- Finite smooth coefficients of one already retained tube, with no
one-way continuation or choice of transition window built into the type. -/
structure SpatialCoefficients (S : SpatialStripTube I (M := M) δ planes) where
  background : Point →ᵇ Z
  domain : Set Z
  domain_open : IsOpen domain
  background_mem : background ∈ boundedCompositionDomain domain
  background_smooth : ContDiffOn ℝ ∞ (fun z ↦ background z) closedStrip
  principal : Z × E → Endo
  zeroth : Z × E → E
  principal_smooth : ContDiffOn ℝ ∞ principal (domain ×ˢ ball (0 : E) S.radius)
  zeroth_smooth : ContDiffOn ℝ ∞ zeroth (domain ×ˢ ball (0 : E) S.radius)

namespace SpatialCoefficients

variable {S : SpatialStripTube I (M := M) δ planes} (C : SpatialCoefficients (Z := Z) S)

/-- The principal of the actual frozen state derivative. -/
def statePrincipal (z : Point) : Endo := C.principal (C.background z, 0)

/-- The complete zeroth coefficient of the actual frozen state derivative. -/
def statePotential (z : Point) : Endo :=
  fderiv ℝ (fun x : E ↦ C.zeroth (C.background z, x)) 0

/-- The state operator is defined by the original spatial tube. -/
def stateOperator : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4 :=
  S.spatialLinearization C.background C.domain C.domain_open
    C.principal C.zeroth C.principal_smooth C.zeroth_smooth

/-- The nonlinear state section whose actual derivative is being used. -/
def stateSection : StripW1p δ planes 4 → StripLp (E := E) 4 :=
  S.spatialSection C.background C.domain C.domain_open
    C.principal C.zeroth C.principal_smooth C.zeroth_smooth

omit [FiniteDimensional ℝ E] in
theorem stateSection_hasFDerivAt : HasFDerivAt C.stateSection C.stateOperator 0 :=
  S.spatialSection_hasFDerivAt_zero C.background C.domain C.domain_open
    C.principal C.zeroth C.principal_smooth C.zeroth_smooth C.background_mem

omit [FiniteDimensional ℝ E] [ProperSpace E] [ProperSpace Z] in
theorem statePrincipal_smooth : ContDiffOn ℝ ∞ C.statePrincipal closedStrip :=
  C.principal_smooth.comp
    (C.background_smooth.prodMk contDiffOn_const)
    (fun z _ ↦ ⟨C.background_mem (subset_closure (mem_range_self z)),
      mem_ball_self S.radius_pos⟩)

omit [FiniteDimensional ℝ E] [ProperSpace E] [ProperSpace Z] in
theorem statePotential_readout (z : Point) :
    C.statePotential z =
      (fderiv ℝ C.zeroth (C.background z, 0)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  let U := C.domain ×ˢ ball (0 : E) S.radius
  have hU : IsOpen U := C.domain_open.prod isOpen_ball
  have hx : (C.background z, (0 : E)) ∈ U :=
    ⟨C.background_mem (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
  have hd := ((C.zeroth_smooth.differentiableOn (by simp) _ hx).differentiableAt
    (hU.mem_nhds hx)).hasFDerivAt
  have hg : HasFDerivAt (fun x : E ↦ (C.background z, x))
      (ContinuousLinearMap.inr ℝ Z E) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id 0)
  exact (hd.comp 0 hg).fderiv

omit [FiniteDimensional ℝ E] [ProperSpace E] [ProperSpace Z] in
theorem statePotential_smooth : ContDiffOn ℝ ∞ C.statePotential closedStrip := by
  have hd := C.zeroth_smooth.fderiv_of_isOpen (m := ∞)
    (C.domain_open.prod isOpen_ball) (by simp)
  have h := (hd.comp (C.background_smooth.prodMk contDiffOn_const)
    (fun z _ ↦ ⟨C.background_mem (subset_closure (mem_range_self z)),
      mem_ball_self S.radius_pos⟩)).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ Z E))
  exact h.congr (fun z _ ↦ C.statePotential_readout z)

omit [FiniteDimensional ℝ E] [ProperSpace E] in
/-- The bounded coefficients are derived from the retained compact
background and its original coefficient domain. -/
theorem exists_stateCoefficient_bound : ∃ B C₀ : ℝ, 0 ≤ B ∧ 0 ≤ C₀ ∧
    ∀ z, ‖C.statePrincipal z‖ ≤ B ∧ ‖C.statePotential z‖ ≤ C₀ := by
  let Q := closure (range C.background) ×ˢ ({0} : Set E)
  let U := C.domain ×ˢ ball (0 : E) S.radius
  have hQ : IsCompact Q :=
    (C.background.isBounded_range.isCompact_closure).prod isCompact_singleton
  have hQU : Q ⊆ U :=
    prod_mono C.background_mem (singleton_subset_iff.mpr (mem_ball_self S.radius_pos))
  have hd := C.zeroth_smooth.fderiv_of_isOpen (m := ∞)
    (C.domain_open.prod isOpen_ball) (by simp)
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn (C.principal_smooth.continuousOn.mono hQU)
  obtain ⟨C₀, hC₀⟩ := hQ.exists_bound_of_continuousOn
    ((hd.continuousOn.clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ Z E))).mono hQU)
  refine ⟨max 0 B, max 0 C₀, le_max_left _ _, le_max_left _ _, fun z ↦ ?_⟩
  have hz : (C.background z, (0 : E)) ∈ Q :=
    ⟨subset_closure (mem_range_self z), mem_singleton _⟩
  refine ⟨(hB _ hz).trans (le_max_right _ _), ?_⟩
  rw [C.statePotential_readout]
  exact (hC₀ _ hz).trans (le_max_right _ _)

omit [FiniteDimensional ℝ E] in
theorem stateOperator_ae (b : StripW1p δ planes 4) :
    C.stateOperator b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + C.statePrincipal z (b.val z).2.2 +
        C.statePotential z (b.val z).1 :=
  S.spatialLinearization_ae C.background C.domain C.domain_open
    C.principal C.zeroth C.principal_smooth C.zeroth_smooth C.background_mem b

omit [FiniteDimensional ℝ E] in
/-- The actual completed derivative, with its precise state completion,
is exactly the jet operator of these same coefficient fields. -/
theorem exists_exactStateOperator :
    ∃ M₀ : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ b : E × E × E,
        M₀ z b = b.2.1 + C.statePrincipal z b.2.2 + C.statePotential z b.1) ∧
      stripJetOperator δ planes 4 M₀ = C.stateOperator := by
  obtain ⟨B, C₀, _, _, hBound⟩ := C.exists_stateCoefficient_bound
  obtain ⟨M₀, hM⟩ := exists_stripCRJetCoefficient_lp C.statePrincipal C.statePotential
    (C.statePrincipal_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
    (C.statePotential_smooth.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
    (B := B) (C := C₀) (fun z _ ↦ (hBound z).1) (fun z _ ↦ (hBound z).2)
  refine ⟨M₀, hM, ?_⟩
  apply ContinuousLinearMap.ext
  intro b
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ planes 4 M₀ b, hM, C.stateOperator_ae b]
    with z hJet hM hL
  exact hJet.trans ((hM (b.val z)).trans hL.symm)

/-- Actual signed end models and literal boundary projections imply
Fredholmness of this exact native state derivative. No state Fredholmness
or vanishing of the asymptotic zeroth coefficient is assumed. -/
theorem stateOperator_isFredholm_of_signedEnds
    (hδ : 0 ≤ δ) (form : Point → SymplecticForm E)
    (J : Point → AlmostComplexStructure E)
    (hPrincipal : ∀ z ∈ closedStrip, C.statePrincipal z = stripAlmostComplexPrincipal J z)
    (hComp : ∀ z ∈ closedStrip, (form z).Compatible (J z))
    (hLag : ∀ b s,
      (form (s, if b = true then (1 : ℝ) else 0)).IsLagrangian (planes b s))
    (Proj : Bool → ℝ → Endo) (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hP : ∀ b s, (Proj b s).range = planes b s)
    {r : ℝ} (hr : 0 < r)
    (Hend : ∀ b : Bool, SignedContinuationTimeEndFrame b
      (if b then δ else -δ) r planes (stripAlmostComplexPrincipal J))
    (hCovariant : ∀ b : Bool, ∃ K ≥ (0 : ℝ), ∀ z ∈
      ({z | (Hend b).depth < signedStripTailLength (!b) z} ∩ openStrip),
      ‖stripFibreCRCorrection (Hend b).intoModel (Hend b).principal
        C.statePotential (Hend b).potential z‖ ≤ K * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (Hend b).outOfModel (stripAlmostComplexPrincipal J)
        (Hend b).potential C.statePotential z‖ ≤ K * Real.exp (-r * |z.1|)) :
    C.stateOperator.IsFredholm := by
  have hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) closedStrip :=
    C.statePrincipal_smooth.congr (fun z hz ↦ (hPrincipal z hz).symm)
  obtain ⟨c, hCore⟩ := exists_continuation_coreModel_of_one_actual_plane
    (form (0, 0)) (J (0, 0)) (planes false 0) (hComp (0, 0) ⟨le_rfl, zero_le_one⟩)
    (hLag false 0)
  obtain ⟨M₀, hM, hLiteral⟩ := C.exists_exactStateOperator
  obtain ⟨B, C₀, hB, hC₀, hBound⟩ := C.exists_stateCoefficient_bound
  have hSymbol : ∀ᵐ z ∂ν, ∀ q : E × E × E,
      M₀ z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 +
        C.statePotential z q.1 := by
    filter_upwards [hM, Floer.openStrip_ae] with z hM hz q
    rw [hM q, hPrincipal z (Ioo_subset_Icc_self hz)]
  have hJBound : ∀ z ∈ openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ B := by
    intro z hz
    rw [← hPrincipal z (Ioo_subset_Icc_self hz)]
    exact (hBound z).1
  rw [← hLiteral]
  exact continuation_isFredholm_of_exactSignedFrames δ hδ c form planes J C.statePotential
    hJs hComp hLag Proj hProj hP M₀ hSymbol ⟨B, hB, hJBound⟩
    C.statePotential_smooth.continuousOn ⟨C₀, hC₀, fun z _ ↦ (hBound z).2⟩
    hr Hend hCovariant hCore

end SpatialCoefficients

end JainFirst.Unconditional.RelativeContinuationFredholm
