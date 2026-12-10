module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFeatureJet
import all JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Floer.StripDomain

/-!
# Full compact feature end jets at the actual relative-section cap

The original compact relative readout uses a cap fixed before the tube is
chosen, typically R = |T₀| + 2. Its frozen clock values are ±(R+1).
This proof keeps the actual complete chord, transverse clock and frame
first jets, using the existing bounded-clock theorem at that exact R.

The older compact Fredholm wrapper specializes the cap to1. No equality
with that different readout or operator is asserted here. This source
only supplies the genuine arbitrary-cap feature/background estimate.
It is uncompiled and outside the active implementation manifest.
-/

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

def compactContinuationFrozenFeatureAt (R : ℝ)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (u : C(Square, M))
    (F : C(Square, E →L[ℝ] A)) (out : Bool) (t : ℝ) : Feature :=
  ((if out = true then -(R + 1) else R + 1),
    cobordismFixedBoundaryFeature i u F (side out, chordParameter t))

/-- The original full-feature proof at any nonnegative retained cap. -/
theorem compactContinuation_fullFeatureJet_at
    (u : ContinuationStrip D lower upper input output)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (out : Bool) (g : C(ChordInterval, M)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (R : ℝ) (hR : 0 ≤ R)
    (L : C(ChordInterval, ℝ)) (hL : ∀ s, L (stripParameter s) = continuationBoundedLength R s)
    (hFInf : ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (side out,chordParameter z.2)) S)
    (hF : FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (side out,chordParameter z.2))
      (tail out) (fun s ↦ Real.exp (-r * |s|))) :
    let l : C(Square, ℝ) := ⟨L ∘ Prod.fst, L.continuous.comp continuous_fst⟩
    let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature i u.map F.matrix))
    let χInf := compactContinuationFrozenFeatureAt R i u.map F.matrix out
    ContDiffOn ℝ ∞ χ S ∧ ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) S ∧
      FullChordJet χ (fun z : Point ↦ χInf z.2) (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let l : C(Square, ℝ) := ⟨L ∘ Prod.fst, L.continuous.comp continuous_fst⟩
  let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature i u.map F.matrix))
  let χInf := compactContinuationFrozenFeatureAt R i u.map F.matrix out
  let μ (s : ℝ) := Real.exp (-r * |s|)
  let clock (z : Point) := L (stripParameter z.1)
  let clockInf (_ : Point) := if out = true then -(R + 1) else R + 1
  let t (z : Point) := (chordParameter z.2 : ℝ)
  let p := i ∘ stripMap u.map
  let pInf (z : Point) := i (u.map (side out,chordParameter z.2))
  have hC : ContDiffOn ℝ ∞ clock S := by
    have hc : clock = fun z : Point ↦ continuationBoundedLength R z.1 :=
      funext fun z ↦ hL z.1
    rw [hc]
    exact ((contDiff_continuationBoundedLength R).comp contDiff_fst).contDiffOn
  have hcJet : FullChordJet clock clockInf (tail out) μ := by
    simpa only [clock, hL, clockInf, μ] using
      fullChordJet_continuationBoundedLength out (R := R) hR μ (fun _ ↦ Real.exp_nonneg _)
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

/-- The complete actual coefficient background converges on the closed
width to the full frozen jet at this same cap. Both boundary times remain
included, and the transverse derivative is retained. -/
theorem compactContinuation_background_closed_at
    (u : ContinuationStrip D lower upper input output)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (F : CobordismFixedBoundaryAmbientFrame i u.map)
    (out : Bool) (g : C(ChordInterval, M)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (R : ℝ) (hR : 0 ≤ R)
    (L : C(ChordInterval, ℝ))
    (hL : ∀ s, L (stripParameter s) = continuationBoundedLength R s)
    (hFInf : ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (side out,chordParameter z.2)) S)
    (hF : FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (side out,chordParameter z.2))
      (tail out) (fun s ↦ Real.exp (-r * |s|)))
    (bg : Point → Feature × (Point →L[ℝ] Feature)) :
    let l : C(Square, ℝ) := ⟨L ∘ Prod.fst, L.continuous.comp continuous_fst⟩
    let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature i u.map F.matrix))
    (∀ z ∈ S, bg z = (χ z, fderivWithin ℝ χ S z)) →
      ∃ B > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖bg (s,t) -
          closedFrozenFeatureJet (compactContinuationFrozenFeatureAt R i u.map F.matrix out) t‖ ≤
            B * Real.exp (-r * |s|) := by
  dsimp only
  intro hbg
  have h := compactContinuation_fullFeatureJet_at
    u i F out g hEnd hg hFace R hR L hL hFInf hF
  exact h.2.2.background_closed_eventually_norm_le
    (h.2.1.differentiableOn (by simp)) bg hbg

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
