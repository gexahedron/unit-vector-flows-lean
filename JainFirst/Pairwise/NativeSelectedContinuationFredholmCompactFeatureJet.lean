module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmClockTail
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTimeJetBound
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenReadout

import all JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Floer.StripDomain

/-! Full finite feature jet of the unchanged original compact readout,
from its genuine physical end map and actual retained ambient frame.
The longitudinal clock has its exact collar value; the transverse clock,
whole varying chord, and derivative of its frame are not frozen to a
midpoint. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures E A)
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "S" => Floer.closedStrip

def compactContinuationFrozenFeature
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (u : C(Square, M))
    (F : C(Square, E →L[ℝ] A)) (out : Bool) (t : ℝ) : Feature :=
  ((if out = true then (-2 : ℝ) else 2),
    cobordismFixedBoundaryFeature i u F (side out, chordParameter t))

theorem compactContinuation_fullFeatureJet
    (u : ContinuationStrip D lower upper input output)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (out : Bool) (g : C(ChordInterval, M)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (L : C(ChordInterval, ℝ)) (hL : ∀ s, L (stripParameter s) = continuationBoundedLength 1 s)
    (hFInf : ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (side out,chordParameter z.2)) S)
    (hF : FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (side out,chordParameter z.2))
      (tail out) (fun s ↦ Real.exp (-r * |s|))) :
    let l : C(Square, ℝ) := ⟨L ∘ Prod.fst, L.continuous.comp continuous_fst⟩
    let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature i u.map F.matrix))
    let χInf := compactContinuationFrozenFeature i u.map F.matrix out
    ContDiffOn ℝ ∞ χ S ∧ ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) S ∧
      FullChordJet χ (fun z : Point ↦ χInf z.2) (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let l : C(Square, ℝ) := ⟨L ∘ Prod.fst, L.continuous.comp continuous_fst⟩
  let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature i u.map F.matrix))
  let χInf := compactContinuationFrozenFeature i u.map F.matrix out
  let μ (s : ℝ) := Real.exp (-r * |s|)
  let clock (z : Point) := L (stripParameter z.1)
  let clockInf (_ : Point) := if out = true then (-2 : ℝ) else 2
  let t (z : Point) := (chordParameter z.2 : ℝ)
  let p := i ∘ stripMap u.map
  let pInf (z : Point) := i (u.map (side out,chordParameter z.2))
  have hC : ContDiffOn ℝ ∞ clock S := by
    have hc : clock = fun z : Point ↦ continuationBoundedLength 1 z.1 :=
      funext fun z ↦ hL z.1
    rw [hc]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hcJet : FullChordJet clock clockInf (tail out) μ := by
    simpa only [clock, hL, clockInf, μ, show (1 : ℝ) + 1 = 2 by norm_num] using
      fullChordJet_continuationBoundedLength out (R := 1) zero_le_one μ (fun _ ↦ Real.exp_nonneg _)
  have ht : ContDiffOn ℝ ∞ t S :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hp : ContDiffOn ℝ ∞ p S := (i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have he : pInf = fun z : Point ↦ i (g (chordParameter z.2)) :=
    funext fun z ↦ congrArg i (hFace (chordParameter z.2))
  have hpInf : ContDiffOn ℝ ∞ pInf S := he.symm ▸ (i.contMDiff.comp_contMDiffOn hg).contDiffOn
  have hpJ : FullChordJet p pInf (tail out) μ :=
    he.symm ▸ fullChordJet_of_endJets u out g hEnd i i.contMDiff (he ▸ hpInf)
  have hb := ht.prodMk (hp.prodMk F.matrix_smooth)
  have hbInf := ht.prodMk (hpInf.prodMk hFInf)
  have hpf := hpJ.prodMk hF
    (hp.differentiableOn (by simp)) (hpInf.differentiableOn (by simp))
    (F.matrix_smooth.differentiableOn (by simp)) (hFInf.differentiableOn (by simp))
  have hbase := (FullChordJet.refl t (tail out) μ (fun _ ↦ Real.exp_nonneg _)).prodMk hpf
    (ht.differentiableOn (by simp)) (ht.differentiableOn (by simp))
    ((hp.prodMk F.matrix_smooth).differentiableOn (by simp)) ((hpInf.prodMk hFInf).differentiableOn (by simp))
  have hCInf : ContDiffOn ℝ ∞ clockInf S := contDiffOn_const
  have hin := hcJet.prodMk hbase (hC.differentiableOn (by simp))
    (hCInf.differentiableOn (by simp)) (hb.differentiableOn (by simp)) (hbInf.differentiableOn (by simp))
  exact ⟨hC.prodMk hb, hCInf.prodMk hbInf, hin⟩

/-- Turn the full physical relative first jet into convergence of the
actual coefficient background. The frozen background is the first
jet of the whole maintained time profile, not a local replacement. -/
theorem FullChordJet.background_eventually_norm_le
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {χ : Point → X} {χInf : ℝ → X}
    {l : Filter ℝ} {μ : ℝ → ℝ}
    (h : FullChordJet χ (fun z : Point ↦ χInf z.2) l μ)
    (hInf : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ χInf t)
    (bg : Point → X × (Point →L[ℝ] X))
    (hbg : ∀ z ∈ S, bg z = (χ z, fderivWithin ℝ χ S z)) :
    ∃ B > 0, ∀ᶠ s in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖bg (s,t) - frozenFeatureJet χInf t‖ ≤ B * μ s := by
  obtain ⟨B,hB,hT⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hT] with s hT t ht
  have ht' : (s,t) ∈ S := Ioo_subset_Icc_self ht
  have he : fderivWithin ℝ (fun z : Point ↦ χInf z.2) S (s,t) =
      (fderiv ℝ χInf t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    exact ((((hInf t ht).hasFDerivAt.comp (s,t) hasFDerivAt_snd).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip (s,t) ht'))
  have hB := hT t ht'
  rw [hbg (s,t) ht', frozenFeatureJet, ← he]
  exact (max_le
    (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans hB


/-- A common closed-width representative retains the one-sided feature
first jet even *at* both boundary times. At interior times it is exactly
the usual derivative of the frozen physical readout. -/
def closedFrozenFeatureJet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (χInf : ℝ → X) (t : ℝ) : X × (Point →L[ℝ] X) :=
  (χInf t, fderivWithin ℝ (fun z : Point ↦ χInf z.2) S (0,t))

theorem closedFrozenFeatureJet_eq_interior
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (χInf : ℝ → X) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hInf : DifferentiableAt ℝ χInf t) :
    closedFrozenFeatureJet χInf t = frozenFeatureJet χInf t := by
  refine Prod.ext rfl ?_
  exact ((hInf.hasFDerivAt.comp (0,t) hasFDerivAt_snd).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip (0,t) (Ioo_subset_Icc_self ht))

theorem FullChordJet.background_closed_eventually_norm_le
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {χ : Point → X} {χInf : ℝ → X}
    {l : Filter ℝ} {μ : ℝ → ℝ}
    (h : FullChordJet χ (fun z : Point ↦ χInf z.2) l μ)
    (hInf : DifferentiableOn ℝ (fun z : Point ↦ χInf z.2) S)
    (bg : Point → X × (Point →L[ℝ] X))
    (hbg : ∀ z ∈ S, bg z = (χ z, fderivWithin ℝ χ S z)) :
    ∃ B > 0, ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖bg (s,t) - closedFrozenFeatureJet χInf t‖ ≤ B * μ s := by
  obtain ⟨B,hB,hT⟩ := h
  refine ⟨B,hB,?_⟩
  filter_upwards [hT] with s hT t ht
  have he := firstJet_timeProfile_keeps_transverse χInf hInf s t ht
  have h := hT t ht
  rw [hbg (s,t) ht, closedFrozenFeatureJet, ← he]
  exact (max_le
    (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans h

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
