module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Native.SpatialRelativeWeakEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripStateDerivative
public import JainFirst.Analysis.SpatialCoefficientFirstJet
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCore
import all JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# The original relative section's derivative at an arbitrary retained state

UNCOMPILED SOURCE CANDIDATE. Outside production, contribution manifests,
and compiler acceptance.

At the actual parameter a, the literal relative section equals the current
fixed-parameter spatial section plus the actual target vector Ψ(0,a) on
the whole original region. Its reference parameter a₀ remains unchanged.
The constant is retained, not assumed to vanish. Exact all-displacement
tail freezing and the original centre equation supply this affine identity.
It gives the original section's genuine state derivative at every regional
state, including every term of its current four-term symbol.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.NativeInterface.V2.SpatialStripTube (coordinateWeakDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict openStrip : Measure Point)

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

variable (C : RetainedNativeChart (Z := Z) family δ
  lower upper lowerBrane upperBrane input output)

/-- The current normalized spatial section uses the literal retained
coefficients at a. It is not asserted equal to the relative section. -/
def retainedContinuationCurrentSpatialSection (a : HilbertParameters) :
    StripW1p δ C.planes 4 → StripLp (E := E) 4 :=
  C.tube.spatialSection C.coefficients.background C.coefficients.domain
    C.coefficients.domain_open
    (fun p ↦ C.coefficients.principal (a, p))
    (fun p ↦ C.coefficients.zeroth (a, p))
    (contDiffOn_coeff_freeze a C.coefficients.principal_smooth)
    (contDiffOn_coeff_freeze a C.coefficients.zeroth_smooth)

/-- Derive the original relative section's uncut formula from the retained
centre equation and exact family collars, on every completed regional state.
Neither tail freezing nor an ambient residual formula is assumed. -/
theorem retainedContinuation_section_ae (a : HilbertParameters)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.tube.region) :
    C.sectionMap (b, a) =ᵐ[μStrip] fun z ↦
      (b.val z).2.1 +
        C.coefficients.principal (a, C.coefficients.background z, C.tube.fullBoundedValue b z)
          (b.val z).2.2 +
        Real.exp (δ * |z.1|) •
          C.coefficients.zeroth (a, C.coefficients.background z, C.tube.fullBoundedValue b z) := by
  have hzero := C.tube.nativeContinuation_centerCoefficient_zero
    family C.centreParameter C.centre C.centre_map
    C.coefficients.background C.coefficients.domain C.coefficients.zeroth
    C.coefficients.zeroth_smooth C.coefficients.background_mem C.coefficients.zeroth_native
  have hball (z : Point) : C.tube.fullBoundedValue b z ∈ ball 0 C.tube.radius :=
    C.tube.value_ball hb (closedStripValuePoint z)
  have h := C.tube.spatialRelativeSection_ae
    C.coefficients.background C.coefficients.domain C.coefficients.domain_open
    C.centreParameter C.coefficients.principal C.coefficients.zeroth
    C.coefficients.principal_smooth C.coefficients.zeroth_smooth 1
    C.coefficients.background_mem hzero b hb a (fun z hz hfar ↦
      C.tube.nativeContinuation_coefficient_freeze family C.centreParameter
        C.coefficients.background C.coefficients.zeroth C.coefficients.zeroth_native
        a hz hfar (hball z))
  rw [← C.coefficients.section_eq] at h
  exact h

/-- On the whole original region, changing the reference normalization
adds exactly the existing relative section value at state zero. The
actual and reference family parameters remain distinct. -/
theorem retainedContinuation_section_eq_offset (a : HilbertParameters)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.tube.region) :
    C.sectionMap (b, a) =
      C.sectionMap (0, a) + retainedContinuationCurrentSpatialSection C a b := by
  have hcentre : (C.sectionMap (0, a) : Point → E) =ᵐ[μStrip] fun z ↦
      Real.exp (δ * |z.1|) • C.coefficients.zeroth (a, C.coefficients.background z, 0) := by
    filter_upwards [retainedContinuation_section_ae C a 0 C.tube.zero_mem_region,
      Lp.coeFn_zero (E × E × E) 4 μStrip] with z hz hraw
    have hread : C.tube.fullBoundedValue 0 z = 0 := by
      rw [_root_.map_zero]
      rfl
    have hraw' : ((0 : StripW1p δ C.planes 4).val z) = 0 := hraw
    simpa only [hraw', hread, Prod.fst_zero, Prod.snd_zero,
      _root_.map_zero, FunLike.coe_zero, Pi.zero_apply, zero_add] using hz
  have hOffset := C.tube.spatialOffsetSection_ae
    C.coefficients.background C.coefficients.domain C.coefficients.domain_open
    (fun p ↦ C.coefficients.principal (a, p))
    (fun p ↦ C.coefficients.zeroth (a, p))
    (contDiffOn_coeff_freeze a C.coefficients.principal_smooth)
    (contDiffOn_coeff_freeze a C.coefficients.zeroth_smooth)
    (C.sectionMap (0, a)) hcentre C.coefficients.background_mem b hb
  apply Lp.ext
  exact (retainedContinuation_section_ae C a b hb).trans hOffset.symm

/-- The actual original relative state derivative equals the derivative
of the current normalized spatial section at the same b and a. This is
proved from equality up to a constant on the original open region. -/
theorem retainedContinuation_state_fderiv_eq_currentSpatialSection
    (a : HilbertParameters) (b : StripW1p δ C.planes 4) (hb : b ∈ C.tube.region) :
    fderiv ℝ (fun q ↦ C.sectionMap (q, a)) b =
      fderiv ℝ (retainedContinuationCurrentSpatialSection C a) b := by
  have hs : ContDiffOn ℝ ∞ (retainedContinuationCurrentSpatialSection C a) C.tube.region :=
    C.tube.spatialSection_smooth
      C.coefficients.background C.coefficients.domain C.coefficients.domain_open
      (fun p ↦ C.coefficients.principal (a, p))
      (fun p ↦ C.coefficients.zeroth (a, p))
      (contDiffOn_coeff_freeze a C.coefficients.principal_smooth)
      (contDiffOn_coeff_freeze a C.coefficients.zeroth_smooth) C.coefficients.background_mem
  have hd := (hs.contDiffAt (C.tube.region_isOpen.mem_nhds hb)).differentiableAt (by simp)
  have he : (fun q ↦ C.sectionMap (q, a)) =ᶠ[𝓝 b]
      fun q ↦ C.sectionMap (0, a) + retainedContinuationCurrentSpatialSection C a q := by
    filter_upwards [C.tube.region_isOpen.mem_nhds hb] with q hq
    exact retainedContinuation_section_eq_offset C a q hq
  exact ((hd.hasFDerivAt.const_add (C.sectionMap (0, a))).congr_of_eventuallyEq he).fderiv

/-- The genuine derivative of the literal original section reads all
four current coefficient terms in the original completed weighted jet.
This is valid at every original regional state and actual parameter. -/
theorem retainedContinuation_state_fderiv_ae
    (a : HilbertParameters) (b : StripW1p δ C.planes 4) (hb : b ∈ C.tube.region)
    (v : StripW1p δ C.planes 4) :
    fderiv ℝ (fun q ↦ C.sectionMap (q, a)) b v =ᵐ[μStrip] fun z ↦
      spatialCoefficientFirstJet (fun p ↦ C.coefficients.principal (a, p))
        (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
        (C.tube.fullBoundedValue b z) (coordinateWeakDerivative b z (0, 1)) (v.val z) := by
  rw [retainedContinuation_state_fderiv_eq_currentSpatialSection C a b hb]
  exact C.tube.spatialSection_fderiv_ae
    C.coefficients.background C.coefficients.domain C.coefficients.domain_open
    (fun p ↦ C.coefficients.principal (a, p))
    (fun p ↦ C.coefficients.zeroth (a, p))
    (contDiffOn_coeff_freeze a C.coefficients.principal_smooth)
    (contDiffOn_coeff_freeze a C.coefficients.zeroth_smooth)
    C.coefficients.background_mem b hb v

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
