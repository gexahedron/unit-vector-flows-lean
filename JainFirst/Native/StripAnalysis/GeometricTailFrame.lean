module

public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
public import JainFirst.Native.BlockF2ActualEndCoefficients
public import JainFirst.Native.StripAnalysis.TailFrame
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Actual normalized tail frames in an arbitrary finite-dimensional chart

In a chart adapted to both branes the trace constraints are constant planes.
The actual smooth principal field then admits the explicit two-edge interpolation
and its decaying inverse.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripChartZerothOrder exists_stripChart_coefficients_decay_of_C1)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E V H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

local notation "Point" => (ℝ × ℝ)
local notation "EndChart" => (PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)

/-- The literal pulled-back principal field in the prescribed corner chart. -/
@[expose] def stripEndChartPrincipal (J : SmoothAlmostComplexStructure I M) (ψ : EndChart) (u : Point → M) : Point → V →L[ℝ] V :=
  J.chartPushforward ψ.toOpenPartialHomeomorph ∘ (ψ ∘ u)

/-- The literal zeroth-order term of the coordinate linearization. -/
@[expose] def stripEndChartZerothOrder (J : SmoothAlmostComplexStructure I M) (ψ : EndChart) (u : Point → M) : Point → V →L[ℝ] V :=
  stripChartZerothOrder
    (J.chartPushforward ψ.toOpenPartialHomeomorph) (ψ ∘ u)

variable [FiniteDimensional ℝ V]

/-- Coordinate C¹ decay in the actual normalized chart gives the full
linearization coefficient profile with its prescribed limiting model. -/
theorem exists_stripEndChart_coefficientDecay_of_C1
    (c : StripTransverseModel V) (J : SmoothAlmostComplexStructure I M)
    (ψ : EndChart) (hzero : (0 : V) ∈ ψ.target)
    (hcenter : J.chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0)
    {u : Point → M} (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ u Floer.closedStrip)
    {ℓ : Filter ℝ} (ρ : ℝ → ℝ) (hρ : Tendsto ρ ℓ (𝓝 0)) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1, u (s, r) ∈ ψ.source ∧
      ‖ψ (u (s, r))‖ + ‖fderivWithin ℝ (ψ ∘ u) Floer.closedStrip (s, r)‖ ≤ C * ρ s) :
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1, u (s, r) ∈ ψ.source ∧
      ‖stripEndChartPrincipal J ψ u (s, r) - c.principal (s, r)‖ +
        ‖fderivWithin ℝ (stripEndChartPrincipal J ψ u) Floer.closedStrip (s, r)‖ +
        ‖stripEndChartZerothOrder J ψ u (s, r)‖ ≤ B * ρ s := by
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  let w := ψ ∘ u
  have hA : ContDiffAt ℝ 1 A 0 :=
    ((contDiffOn_partialChartStructure J ψ).of_le (by simp)).contDiffAt (ψ.open_target.mem_nhds hzero)
  have hw : ∀ᶠ s in ℓ, ∀ r ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ w Floer.closedStrip (s, r) ∧
      ‖w (s, r)‖ + ‖fderivWithin ℝ w Floer.closedStrip (s, r)‖ ≤ C * ρ s := by
    filter_upwards [hProfile] with s hs
    intro r hr
    refine ⟨?_, (hs r hr).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    exact (ψ.mdifferentiableAt (by simp) (hs r hr).1).comp_mdifferentiableWithinAt (s, r)
      (hu.mdifferentiableOn (by simp) (s, r) hr)
  obtain ⟨B, hB, hest⟩ := exists_stripChart_coefficients_decay_of_C1 A hA w ρ hρ hC hw
  refine ⟨B, hB, ?_⟩
  filter_upwards [hest, hProfile] with s hs hp
  intro r hr
  refine ⟨(hp r hr).1, ?_⟩
  simpa only [stripEndChartPrincipal, stripEndChartZerothOrder, A, w, hcenter, Function.comp_apply,
    StripTransverseModel.principal] using hs r hr

/-- The actual coefficient profile in a simultaneous brane chart constructs
the exact inverse frame maps on a sufficiently far tail of its region. -/
theorem exists_geometric_stripEndFrame_on_region
    (c : StripTransverseModel V) (J : SmoothAlmostComplexStructure I M)
    (ψ : EndChart) {u : Point → M}
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ u Floer.closedStrip)
    {U : Set Point} (hU : IsOpen U) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hProf : ∀ z ∈ U ∩ Floer.closedStrip, u z ∈ ψ.source ∧
      ‖stripEndChartPrincipal J ψ u z - c.principal z‖ +
        ‖fderivWithin ℝ (stripEndChartPrincipal J ψ u) Floer.closedStrip z‖ +
        ‖stripEndChartZerothOrder J ψ u z‖ ≤ B * Real.exp (-κ * |z.1|)) :
    ∃ R ≥ (0 : ℝ), ∃ F : StripTransverseLocalFrame c.planes
        (stripEndChartPrincipal J ψ u) κ,
      F.model = c ∧ F.region = U ∩ {z : Point | R < |z.1|} ∧
      ∀ z ∈ F.region ∩ Floer.closedStrip, u z ∈ ψ.source ∧
        ‖stripEndChartZerothOrder J ψ u z‖ ≤ B * Real.exp (-κ * |z.1|) := by
  let w := ψ ∘ u
  have hw : ContDiffOn ℝ ∞ w (U ∩ Floer.closedStrip) :=
    (ψ.contMDiffOn.comp (hu.mono inter_subset_right) (fun z hz ↦ (hProf z hz).1)).contDiffOn
  have htarget : MapsTo w (U ∩ Floer.closedStrip) ψ.target :=
    fun z hz ↦ ψ.map_source (hProf z hz).1
  have hJ : ContDiffOn ℝ ∞ (stripEndChartPrincipal J ψ u) (U ∩ Floer.closedStrip) :=
    (contDiffOn_partialChartStructure J ψ).comp hw htarget
  have hSq (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : V) :
      stripEndChartPrincipal J ψ u z (stripEndChartPrincipal J ψ u z v) = -v := by
    let q := w z
    have hq : q ∈ ψ.target := htarget hz
    have hx : u z ∈ ψ.source := (hProf z hz).1
    have hψs : ψ.symm q = u z := ψ.left_inv hx
    have hχ : MDifferentiableAt I 𝓘(ℝ, V) ψ (ψ.symm q) :=
      ψ.mdifferentiableAt (by simp) (hψs.symm ▸ hx)
    have hχInv : MDifferentiableAt 𝓘(ℝ, V) I ψ.symm q :=
      ψ.symm.mdifferentiableAt (by simp) hq
    simpa only [stripEndChartPrincipal, q, w, Function.comp_apply,
      SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
        (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
          ψ.toOpenPartialHomeomorph hq hχ hχInv v
  have hJet (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) :
      ‖stripEndChartPrincipal J ψ u z - c.principal z‖ +
        ‖fderivWithin ℝ (stripEndChartPrincipal J ψ u) Floer.closedStrip z‖ ≤
          B * Real.exp (-κ * |z.1|) :=
    (le_add_of_nonneg_right (norm_nonneg (stripEndChartZerothOrder J ψ u z))).trans (hProf z hz).2
  obtain ⟨R, hR, F, hFc, hFr⟩ := exists_stripTransverseLocalFrame_of_principal_decay c
    hU (stripEndChartPrincipal J ψ u) hJ hSq hκ hB hJet
  refine ⟨R, hR, F, hFc, hFr, fun z hz ↦ ?_⟩
  have hzU : z ∈ U ∩ Floer.closedStrip := by rw [hFr] at hz; exact ⟨hz.1.1, hz.2⟩
  have h := hProf z hzU
  exact ⟨h.1, (le_add_of_nonneg_left (by positivity :
    0 ≤ ‖stripEndChartPrincipal J ψ u z - c.principal z‖ +
      ‖fderivWithin ℝ (stripEndChartPrincipal J ψ u) Floer.closedStrip z‖)).trans h.2⟩

end JainFirst.Native.StripAnalysis
