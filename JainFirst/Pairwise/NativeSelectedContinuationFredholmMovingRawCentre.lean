module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingEndGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTimeJetBound
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
import all JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-! The original physical moving solution has a full end jet at its true
constant chord. The selected raw tube centre is its inverse-shear image
and therefore has an entire nonconstant width profile with that same
rate. This controls the literal input to the original finite readout. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis
open Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "S" => Floer.closedStrip
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

theorem movingContinuation_rawCentre_fullChordJet
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output)
    (out : Bool) (x₀ : Target) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out (ContinuousMap.const _ x₀) r)
    (hFace : ∀ τ : ChordInterval, u.map (side out,τ) = x₀) :
    let v := planarGaugePullbackCenter W forward u.map
    let B (z : Point) := i (v (side out,chordParameter z.2))
    ContDiffOn ℝ ∞ B S ∧
      FullChordJet (i ∘ stripMap v) B (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let v := planarGaugePullbackCenter W forward u.map
  let c (q : Square) := taperedGaugeClock forward q
  let cInf := frozenTaperedGaugeClock forward out
  let C (z : Point) := c (stripParameter z.1,chordParameter z.2)
  let p := i ∘ stripMap u.map
  let μ (s : ℝ) := Real.exp (-r * |s|)
  let P (z : Point) := (C z,p z)
  let PInf (t : ℝ) := (cInf t,i x₀)
  let Φ (p : ℝ × A) := planarGaugeAmbientMotion W (-p.1) p.2
  have hc : ContDiffOn ℝ ∞ C S := contDiffOn_taperedGaugeClock forward
  have hP : ContDiffOn ℝ ∞ P S := hc.prodMk ((i).contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have hcInf : ContDiff ℝ ∞ cInf := (contDiff_const.sub contDiff_id).mul contDiff_const
  have hPInf : ContDiff ℝ ∞ PInf := hcInf.prodMk contDiff_const
  have hΦ : ContDiff ℝ ∞ Φ :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_fst.neg.prodMk contDiff_snd)
  have hcJet := fullChordJet_taperedGaugeClock forward out μ (fun _ ↦ Real.exp_nonneg _)
  have hConst : ContDiffOn ℝ ∞ (fun _ : Point ↦ i x₀) S := contDiffOn_const
  have huJet : FullChordJet p (fun _ : Point ↦ i x₀) (tail out) μ :=
    fullChordJet_of_endJets u out (ContinuousMap.const _ x₀) hEnd i (i).contMDiff hConst
  have hInf : ContDiffOn ℝ ∞ (fun z : Point ↦ PInf z.2) S := (hPInf.comp contDiff_snd).contDiffOn
  have hp := hcJet.prodMk huJet (hc.differentiableOn (by simp))
    ((hcInf.comp contDiff_snd).contDiffOn.differentiableOn (by simp))
    (((i).contMDiff.comp_contMDiffOn u.smooth).contDiffOn.differentiableOn (by simp))
    (hConst.differentiableOn (by simp))
  let C₀ (q : Square) := (c q,i (u.map q))
  have hC₀ : Continuous C₀ := (continuous_taperedGaugeClock forward).prodMk
    ((i).contMDiff.continuous.comp u.map.continuous)
  obtain ⟨B,hB⟩ := (isCompact_range hC₀).exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨B',hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := PInf) hPInf.continuous.continuousOn
  obtain ⟨A₀,hA₀,hDer⟩ := exists_firstJetBound_timeProfile PInf hInf
  have hJet := hp.comp (hP.differentiableOn (by simp)) (hInf.differentiableOn (by simp)) Φ hΦ hA₀
    (R := max B B') (fun z _ ↦ mem_closedBall_zero_iff.mpr ((hB _
      (mem_range_self (stripParameter z.1,chordParameter z.2))).trans (le_max_left _ _)))
    (fun z hz ↦ mem_closedBall_zero_iff.mpr ((hB' z.2 hz).trans (le_max_right _ _))) hDer
  have hExact (z : Point) : Φ (P z) = i (stripMap v z) := by
    exact planarGaugeAmbientMotion_inclusion W (-C z) (stripMap u.map z)
  have hEndEq (z : Point) (hz : z ∈ S) : Φ (PInf z.2) = i (v (side out,chordParameter z.2)) := by
    change planarGaugeAmbientMotion W (-frozenTaperedGaugeClock forward out z.2) (i x₀) = _
    rw [frozenTaperedGaugeClock_atFace forward out hz, planarGaugeAmbientMotion_inclusion]
    exact congrArg (fun y : Target ↦ i (planarGaugeMotion W (-c (side out,chordParameter z.2)) y))
      (hFace (chordParameter z.2)).symm
  have hSmooth : ContDiffOn ℝ ∞ (fun z : Point ↦ Φ (PInf z.2)) S := hΦ.comp_contDiffOn hInf
  refine ⟨hSmooth.congr fun z hz ↦ (hEndEq z hz).symm, hJet.congr ?_ ?_⟩
  · have H : Φ ∘ P = i ∘ stripMap v := funext hExact
    rw [H]
    exact Eventually.of_forall (fun _ _ _ ↦ ⟨rfl, EventuallyEq.rfl⟩)
  · refine Eventually.of_forall fun s t ht ↦ ⟨hEndEq (s,t) ht, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hEndEq z hz

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
