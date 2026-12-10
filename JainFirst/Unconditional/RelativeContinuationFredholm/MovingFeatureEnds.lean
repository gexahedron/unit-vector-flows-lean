module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingFrameEnds
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFeatureJet
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceGeometry
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock
import all JainFirst.Floer.StripDomain

/-! Full end jets for the actual round-trip reference chart. Its relative
source gauge is exactly the identity on both physical tails; all sphere
rotations and the full transverse first jet remain those of the selected
frame. The bounded source cutoff is the actual finite reference cutoff. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop

section ReferenceCentre

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The relative chart change has the identity germ on each tail, so its
ambient centre has the full original chord jet at the retained rate. -/
theorem relativeReference_rawCentre_fullChordJet
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output) (Tref : ℝ)
    (out : Bool) (g : C(ChordInterval, Target)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) S)
    (hFace : ∀ τ : ChordInterval, u.map (side out,τ) = g τ) :
    let v := sectionGaugePhysicalMap W forward Tref 0 u.map
    let B (z : Point) := incl (v (side out,chordParameter z.2))
    ContDiffOn ℝ ∞ B S ∧
      FullChordJet (incl ∘ stripMap v) B (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let v := sectionGaugePhysicalMap W forward Tref 0 u.map
  let B (z : Point) := incl (v (side out,chordParameter z.2))
  have hFaceV (t : ChordInterval) : v (side out,t) = g t := by
    have H := sectionGaugePhysicalMap_chords W forward Tref 0 u.map t
    cases out
    · exact H.2.trans (hFace t)
    · exact H.1.trans (hFace t)
  have he : B = fun z : Point ↦ incl (g (chordParameter z.2)) :=
    funext fun z ↦ congrArg incl (hFaceV (chordParameter z.2))
  have hB : ContDiffOn ℝ ∞ B S := he.symm ▸ ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
  have hJet := fullChordJet_of_endJets u out g hEnd incl (incl).contMDiff
    (((incl).contMDiff.comp_contMDiffOn hg).contDiffOn)
  refine ⟨hB, hJet.congr ?_ ?_⟩
  · have hTail : ∀ᶠ s in tail out,
        if out = true then s < -(|Tref| + 2) else |Tref| + 2 < s := by
      cases out
      · exact eventually_gt_atTop (|Tref| + 2)
      · exact eventually_lt_atBot (-(|Tref| + 2))
    let U : Set Point := {z | if out = true then z.1 < -(|Tref| + 2) else |Tref| + 2 < z.1}
    have hU : IsOpen U := by
      cases out
      · exact isOpen_lt continuous_const continuous_fst
      · exact isOpen_lt continuous_fst continuous_const
    have hEq (z : Point) (hz : z ∈ U) :
        (incl ∘ stripMap u.map) z = (incl ∘ stripMap v) z := by
      have ht : z.1 ∈ sourceTails (|Tref| + 2) := by
        cases out
        · exact Or.inr hz.le
        · exact Or.inl hz.le
      have hc := (referenceClock_common_tails forward Tref ht (chordParameter z.2)).1
      change incl (stripMap u.map z) =
        incl (planarGaugeMotion W
          (sectionGaugeClock forward Tref 0 (stripParameter z.1,chordParameter z.2))
          (stripMap u.map z))
      rw [hc, planarGaugeMotion_zero]
    filter_upwards [hTail] with s hs t _
    refine ⟨hEq (s,t) hs, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hU.mem_nhds (show (s,t) ∈ U from hs))] with z hz
    exact hEq z hz
  · exact Eventually.of_forall fun s t _ ↦
      ⟨(congrArg incl (hFaceV (chordParameter t))).symm,
        Eventually.of_forall fun z ↦
          (congrArg incl (hFaceV (chordParameter z.2))).symm⟩

end ReferenceCentre

section Feature

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures E A)

def relativeReferenceFrozenFeature
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (u : C(Square, M))
    (F : C(Square, E →L[ℝ] A)) (cap : ℝ) (out : Bool) (t : ℝ) : Feature :=
  ((if out = true then -(cap + 1) else cap + 1),
    cobordismFixedBoundaryFeature i u F (side out, chordParameter t))

omit [FiniteDimensional ℝ A] [IsManifold I ∞ M] in
theorem relativeReference_fullFeatureJet
    (u : C(Square, M))
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (F : CobordismFixedBoundaryAmbientFrame i u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    (cap : ℝ) (hcap : 0 ≤ cap) (out : Bool) {r : ℝ}
    (hpInf : ContDiffOn ℝ ∞ (fun z : Point ↦ i (u (side out,chordParameter z.2))) S)
    (hpJ : FullChordJet (i ∘ stripMap u)
      (fun z : Point ↦ i (u (side out,chordParameter z.2)))
      (tail out) (fun s ↦ Real.exp (-r * |s|)))
    (L : C(ChordInterval, ℝ)) (hL : ∀ s, L (stripParameter s) = continuationBoundedLength cap s)
    (hFInf : ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (side out,chordParameter z.2)) S)
    (hF : FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (side out,chordParameter z.2))
      (tail out) (fun s ↦ Real.exp (-r * |s|))) :
    let l : C(Square, ℝ) := ⟨L ∘ Prod.fst, L.continuous.comp continuous_fst⟩
    let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature i u F.matrix))
    let χInf := relativeReferenceFrozenFeature i u F.matrix cap out
    ContDiffOn ℝ ∞ χ S ∧ ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) S ∧
      FullChordJet χ (fun z : Point ↦ χInf z.2) (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let l : C(Square, ℝ) := ⟨L ∘ Prod.fst, L.continuous.comp continuous_fst⟩
  let χ := stripMap (l.prodMk (cobordismFixedBoundaryFeature i u F.matrix))
  let χInf := relativeReferenceFrozenFeature i u F.matrix cap out
  let μ (s : ℝ) := Real.exp (-r * |s|)
  let clock (z : Point) := L (stripParameter z.1)
  let clockInf (_ : Point) := if out = true then -(cap + 1) else cap + 1
  let t (z : Point) := (chordParameter z.2 : ℝ)
  let p := i ∘ stripMap u
  let pInf (z : Point) := i (u (side out,chordParameter z.2))
  have hC : ContDiffOn ℝ ∞ clock S := by
    have hc : clock = fun z : Point ↦ continuationBoundedLength cap z.1 :=
      funext fun z ↦ hL z.1
    rw [hc]
    exact ((contDiff_continuationBoundedLength cap).comp contDiff_fst).contDiffOn
  have hcJet : FullChordJet clock clockInf (tail out) μ := by
    simpa only [clock, hL, clockInf, μ] using
      fullChordJet_continuationBoundedLength out (R := cap) hcap μ (fun _ ↦ Real.exp_nonneg _)
  have ht : ContDiffOn ℝ ∞ t S :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hp : ContDiffOn ℝ ∞ p S := (i.contMDiff.comp_contMDiffOn hu).contDiffOn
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


end «Feature»

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
