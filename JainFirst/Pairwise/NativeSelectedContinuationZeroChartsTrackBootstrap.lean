module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsTrackForcing
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-! Boundary bootstrapping for the literal completed continuation solution
at an original time collar, with the original domain-dependent data. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Native.StripAnalysis NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "IG" => (ModelWithCorners.prod Ic I)
local notation "IF" => 𝓘(ℝ, F × F)

variable (S : SpatialStripTube I (M := M) δ planes) (side : Bool)

/-- Apply the half-plane bootstrap to the graph in a chart adapted to the
actual moving trace. The conclusion projects back to the exact physical map,
including the original edge point, without requiring the weighted state to
have been in a smooth core. -/
theorem continuation_completed_physicallySmooth_at_edge
    (D : ContinuationData form) (hω : form.IsNondegenerate)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region) (s : ℝ)
    (track : Set (ℂ × M))
    (hTrace : ∀ r : ℝ, ((r : ℂ), stripMap (S.map b) (stripBoundaryPoint side (r : ℂ))) ∈ track)
    (ψ : PartialDiffeomorph IG IF (ℂ × M) (F × F) ∞)
    (had : IsAdaptedChart (boundaryTrackComplex D side) track ψ.toOpenPartialHomeomorph)
    (hAt : let z : ℂ := (stripBoundarySign side * s : ℝ)
      (z, stripMap (S.map b) (stripBoundaryPoint side z)) ∈ ψ.source)
    {width : ℝ} (hWidthPos : 0 < width) (hWidth : width ≤ 1)
    (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
    (hCoefficients : ∀ w ∈ Floer.openStrip, ∀ x ∈ ball (0 : E) S.radius,
      principal w x = S.continuationPrincipalInFrame D w x ∧
        lower w x = S.continuationZerothResidualInFrame D w x)
    (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ principal (z.re,z.im) x) (fun z x ↦ -lower (z.re,z.im) x)
      (fun z ↦ S.fullBoundedValue b (z.re,z.im))) :
    ContMDiffWithinAt 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip
      (s, stripBoundaryTime side) := by
  let w₀ : Point := (s, stripBoundaryTime side)
  let f : ℂ → M := fun z ↦ stripMap (S.map b) (stripBoundaryPoint side z)
  let graph : ℂ → ℂ × M := fun z ↦ (z, f z)
  let g : ℂ → F × F := ψ ∘ graph
  let Ω : Opens ℂ := ⟨{z | z.im < width} ∩ graph ⁻¹' ψ.source,
    (isOpen_lt Complex.continuous_im continuous_const).inter
      (ψ.open_source.preimage (continuous_id.prodMk
        ((SpatialStripTube.continuous_stripMap (S.map b)).comp
          (contDiff_stripBoundaryPoint side).continuous)))⟩
  let H : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  let U : Set (ℂ × (F × F)) := univ ×ˢ ψ.target
  let J := boundaryTrackComplex D side
  have hSource (z : ℂ) (hz : z ∈ H) : graph z ∈ ψ.source := hz.1.2
  have hTarget (z : ℂ) (hz : z ∈ H) : g z ∈ ψ.target := ψ.map_source (hSource z hz)
  have hweak := continuation_weak_in_adaptedTrackChart S side D b hb Ω ψ
    (fun z hz ↦ lt_of_lt_of_le hz.1 hWidth) hSource principal lower hCoefficients hWeak
  have htrace (r : ℝ) (hr : (r : ℂ) ∈ Ω) : (g r).2 = 0 :=
    (had.isImage.apply_mem_iff (hSource r ⟨hr, by simp⟩)).2 (hTrace r)
  have hstd (r : ℝ) (hr : (r : ℂ) ∈ Ω) :
      J.chartPushforward ψ.toOpenPartialHomeomorph (g r) =
        (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) :=
    had.chartPushforward_of_snd_eq_zero (g r) (hTarget r ⟨hr, by simp⟩) (htrace r hr)
  have hsq : ∀ᵐ z ∂volume.restrict H,
      J.chartPushforward ψ.toOpenPartialHomeomorph (g z) *
        J.chartPushforward ψ.toOpenPartialHomeomorph (g z) = -1 := by
    refine ae_restrict_of_forall_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const Complex.continuous_im).measurableSet) (fun z hz ↦ ?_)
    apply ContinuousLinearMap.ext
    intro w
    have hT := hTarget z hz
    change J.chartPushforward ψ.toOpenPartialHomeomorph (g z)
      (J.chartPushforward ψ.toOpenPartialHomeomorph (g z) w) = -w
    exact J.chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph hT
      (ψ.mdifferentiableAt (by simp) (ψ.map_target hT))
      (ψ.symm.mdifferentiableAt (by simp) hT) w
  have hJ : ContDiffOn ℝ ∞ (fun q : ℂ × (F × F) ↦
      J.chartPushforward ψ.toOpenPartialHomeomorph q.2) U := by
    have hC : ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target :=
      J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn (by simp)
    exact hC.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)
  have hg : ContDiffOn ℝ ∞ g H :=
    contDiffOn_of_isWeakCauchyRiemannOn_halfPlane_prod (Ω := Ω) (W := U)
      (isOpen_univ.prod ψ.open_target) (hJ.mono inter_subset_left)
      ((continuationTrackForcing_contDiffOn D hω side ψ).mono inter_subset_left)
      (fun z hz ↦ ⟨mem_univ _, hTarget z hz⟩) hsq htrace hstd hweak
  have hPhysicalGraph : ContMDiffOn Ic IG ∞ graph H :=
    (ψ.symm.contMDiffOn.comp hg.contMDiffOn hTarget).congr
      (fun z hz ↦ (ψ.left_inv (hSource z hz)).symm)
  have hphysical : ContMDiffOn Ic I ∞ f H := contMDiff_snd.comp_contMDiffOn hPhysicalGraph
  let e : ℂ ≃L[ℝ] Point := Complex.equivRealProdCLM
  let β : Point → ℂ := stripBoundaryComplexMap side ∘ e.symm
  have hβ : ContDiff ℝ ∞ β := (contDiff_stripBoundaryComplexMap side).comp e.symm.contDiff
  have hleft (p : Point) : stripBoundaryPoint side (β p) = p := by
    change e (stripBoundaryComplexMap side (stripBoundaryComplexMap side (e.symm p))) = p
    rw [stripBoundaryComplexMap_involutive, e.apply_symm_apply]
  have hright (z : ℂ) : β (stripBoundaryPoint side z) = z := by
    change stripBoundaryComplexMap side (e.symm (e (stripBoundaryComplexMap side z))) = z
    rw [e.symm_apply_apply, stripBoundaryComplexMap_involutive]
  have hβstrip (w : Point) (hw : w ∈ Floer.closedStrip) : β w ∈ complexClosedStrip := by
    apply stripBoundaryComplexMap_mapsTo side
    change e (e.symm w) ∈ Floer.closedStrip
    simpa only [e.apply_symm_apply] using hw
  let z₀ : ℂ := (stripBoundarySign side * s : ℝ)
  have hz₀ : stripBoundaryPoint side z₀ = w₀ := by
    dsimp only [z₀, w₀]
    rw [stripBoundaryPoint_ofReal]
    cases side <;> simp [stripBoundarySign]
  have hβ₀ : β w₀ = z₀ := hz₀ ▸ hright z₀
  have hβmem : β w₀ ∈ Ω := by
    rw [hβ₀]
    refine ⟨?_, ?_⟩
    · change z₀.im < width
      simpa only [z₀, Complex.ofReal_im] using hWidthPos
    · exact hAt
  let N : Set Point := β ⁻¹' (Ω : Set ℂ)
  have hN : IsOpen N := Ω.isOpen.preimage hβ.continuous
  have hw₀ : w₀ ∈ Floer.closedStrip := by cases side <;> simp [w₀, stripBoundaryTime, Floer.closedStrip]
  have hβmap : MapsTo β (N ∩ Floer.closedStrip) H :=
    fun w hw ↦ ⟨hw.1, (hβstrip w hw.2).1⟩
  have hmap : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) (N ∩ Floer.closedStrip) :=
    (hphysical.comp hβ.contDiffOn.contMDiffOn hβmap).congr
      (fun w _ ↦ congrArg (stripMap (S.map b)) (hleft w).symm)
  have hsmooth : ContMDiffWithinAt 𝓘(ℝ, Point) I ∞ (stripMap (S.map b)) Floer.closedStrip w₀ :=
    (hmap w₀ ⟨hβmem, hw₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hβmem)) self_mem_nhdsWithin)
  exact hsmooth

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
