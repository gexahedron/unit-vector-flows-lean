module

public import JainFirst.Pairwise.NativePrescribedTransportFrameGauge
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslationDecay
public import JainFirst.Native.StripAnalysis.StripLongitudinalTailBounds
import all JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain

/-!
# Physical translation in the same retained compact readout

The original two full parametrized chords disappear after longitudinal
differentiation. The actual full end jets therefore give a rate strictly
above the original weight for the physical velocity and its full first
jet. The retained physical-feature bound supplies the derivative bound
of the same frame; no extra native decay or frame estimate is assumed.

The resulting nonzero completed vector belongs to the original readout's
trace planes and has the exact weighted physical translation jet. The
normalized functional is an auxiliary analytic slice for an isolation
argument; it does not replace any retained paper phase. Kernel membership,
nearby-zero realization and an index value are separate attachments.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

private local instance retainedTranslationFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

section ActualReadout

variable {D : Type} [Fintype D]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {A : StripData form}
  {L₀ L₁ : Set (D → UnitSphere)}
  {input output : HamiltonianChord A L₀ L₁}
  {v : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁)
    input.val output.val}
  {δ cutoff : ℝ}

local notation "Fibre" => D → R²
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

/-- Full end jets at the two actual chord paths give decay of the exact
native longitudinal field in this same retained frame. The minimum rate
is still strictly above the original δ. -/
theorem FixedSphereProductReadoutGeometry.exists_actualLongitudinalDecay
    {C : FixedSphereProductReadout j₀ j₁ v δ cutoff}
    (g : FixedSphereProductReadoutGeometry C)
    (hEnd : ContinuationStripFullEndJets v δ) :
    ∃ rate > δ, ∃ B > (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖(cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame z,
        fderivWithin ℝ
          (cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame)
          Floer.closedStrip z (1, 0),
        fderivWithin ℝ
          (cobordismFixedBoundary_longitudinalField v.map g.ambientFrame.frame)
          Floer.closedStrip z (0, 1))‖ ≤
        B * Real.exp (-(rate * |z.1|)) := by
  obtain ⟨rp, rn, hrp, hrn, hδp, hδn, hp, hn, _⟩ := hEnd
  let rate := min rp rn
  have hRate : δ < rate := lt_min hδp hδn
  have hRate₀ : 0 ≤ rate := (lt_min hrp hrn).le
  let f : Point → D → Vec3 := incl ∘ stripMap v.map
  let ends (out : Bool) (t : ℝ) : D → Vec3 :=
    incl ((if out then output.val else input.val) (chordParameter t))
  have hEnds (out : Bool) :
      ContDiffOn ℝ ∞ (ends out) (Icc (0 : ℝ) 1) := by
    cases out
    · exact (incl.contMDiff.comp_contMDiffOn input.property.2.2.1).contDiffOn
    · exact (incl.contMDiff.comp_contMDiffOn output.property.2.2.1).contDiffOn
  have hTransfer (out : Bool) {r : ℝ} (hle : rate ≤ r)
      (H : ContinuationEndJetsAt v out (if out then output.val else input.val) r)
      (k : ℕ) :
      ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip,
        (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k
          (fun w : Point ↦ f w - ends out w.2) Floer.closedStrip z‖ ≤
          B * Real.exp (-(rate * |z.1|)) := by
    obtain ⟨B, R, hB, hR, h⟩ := H.1 incl incl.contMDiff k
    refine ⟨B, R, hB, hR, fun z hz hs ↦ ?_⟩
    have hbound := h z.1 z.2 hz hs
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by
        simpa only [neg_mul] using
          mul_le_mul_of_nonneg_right (neg_le_neg hle) (abs_nonneg z.1))) hB)
  have hJets (out : Bool) (k : ℕ) :
      ∃ B R : ℝ, 0 ≤ B ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip,
        (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k
          (fun w : Point ↦ f w - ends out w.2) Floer.closedStrip z‖ ≤
          B * Real.exp (-(rate * |z.1|)) := by
    cases out
    · exact hTransfer false (min_le_left _ _) hp k
    · exact hTransfer true (min_le_right _ _) hn k
  obtain ⟨_, _, B₀, _, hBounds⟩ :=
    exists_strip_longitudinal_bounds_of_chordJets f
      (incl.contMDiff.comp_contMDiffOn v.smooth).contDiffOn ends hEnds hRate₀ hJets
  have hAmbient (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖cobordismFixedBoundary_ambientVelocity incl v.map z‖ ≤
          B₀ * Real.exp (-(rate * |z.1|)) ∧
      ‖fderivWithin ℝ (cobordismFixedBoundary_ambientVelocity incl v.map)
          Floer.closedStrip z‖ ≤ B₀ * Real.exp (-(rate * |z.1|)) := by
    have hb := (hBounds z hz).2
    change ‖cobordismFixedBoundary_ambientVelocity incl v.map z‖ +
      ‖fderivWithin ℝ (cobordismFixedBoundary_ambientVelocity incl v.map)
        Floer.closedStrip z‖ ≤ B₀ * Real.exp (-(rate * |z.1|)) at hb
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hb,
      (le_add_of_nonneg_left (norm_nonneg _)).trans hb⟩
  obtain ⟨Kframe, hKframe, hFrame⟩ :=
    retainedPhysicalGeometry_matrix_firstJetBound g
  obtain ⟨B, hB, hDecay⟩ :=
    exists_cobordismFixedBoundary_longitudinal_decay_of_ambientJets
      incl v.map g.ambientFrame v.smooth (R := 0) (rate := rate) (C := B₀)
      hKframe (fun z hz _ ↦ hAmbient z hz) (fun z hz _ ↦ hFrame z hz)
  exact ⟨rate, hRate, B, hB, fun z hz ↦ hDecay z hz (abs_nonneg _)⟩

/-- Use this same readout, in particular P.reference when supplied by the
retained packet, to construct the exact nonzero weighted physical orbit.
No native decay, frame bound, kernel condition or phase conclusion is
an input. The normalized functional is only an auxiliary analytic slice. -/
theorem FixedSphereProductReadoutGeometry.exists_weightedPhysicalTranslation
    {C : FixedSphereProductReadout j₀ j₁ v δ cutoff}
    (g : FixedSphereProductReadoutGeometry C)
    (u : Strip A input output) (hPhysical : v.map = u.map)
    (hu : u.Nonstationary) (hEnd : ContinuationStripFullEndJets v δ) :
    ∃ (orbit : StripW1p δ C.planes 4)
      (slice : StripW1p δ C.planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[μStrip]
        stripJet δ (fun z ↦
          (g.ambientFrame.frame (stripParameter z.1, chordParameter z.2)).symm
            (mfderiv 𝓘(ℝ, Point) (sphereProductModel D) (stripMap v.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ slice orbit = 1 := by
  obtain ⟨rate, hRate, B, _, hDecay⟩ := g.exists_actualLongitudinalDecay hEnd
  let w : Strip A input output :=
    { map := v.map
      atOutput := by simpa only [hPhysical] using u.atOutput
      atInput := by simpa only [hPhysical] using u.atInput
      atLower := by simpa only [hPhysical] using u.atLower
      atUpper := by simpa only [hPhysical] using u.atUpper
      smooth := v.smooth
      equation := by simpa only [hPhysical] using u.equation
      finiteEnergy := by simpa only [hPhysical] using u.finiteEnergy }
  have hw : w.Nonstationary := by
    simpa only [Strip.Nonstationary, w, hPhysical] using hu
  rw [g.planes_eq_original]
  exact exists_cobordismFixedBoundary_weightedTranslation_of_decay
    incl j₀ j₁ w hw v.atLower v.atUpper g.ambientFrame
    (R := 0) hRate (fun z hz _ ↦ hDecay z hz)

end ActualReadout

end JainFirst.Pairwise.NativeRelativeContinuationSection
