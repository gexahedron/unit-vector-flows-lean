module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingRawCentre
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFeatureJet
import all JainFirst.Pairwise.NativeSelectedContinuationSectionReadout

/-! Continuation feature jets in the literal moved physical chart,
including its raw centre, raw frame, genuine taper, and both clocks.
A longitudinally frozen profile still retains their full time variation. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData Unconditional.ContinuationEndJets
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

theorem movingContinuation_fullFeatureJet
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output)
    (out : Bool) (x₀ : Target) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out (ContinuousMap.const _ x₀) r)
    (hFace : ∀ τ : ChordInterval, u.map (side out,τ) = x₀)
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u.map))
    (c : C(ChordInterval, ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (hFInf : ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (side out,chordParameter z.2)) S)
    (hF : FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (side out,chordParameter z.2))
      (tail out) (fun s ↦ Real.exp (-r * |s|))) :
    let v := planarGaugePullbackCenter W forward u.map
    let χ := stripMap (compactContinuationPhysicalFeature forward c
      (cobordismFixedBoundaryFeature i v F.matrix))
    let χInf := movingContinuationFrozenFeature forward v F out
    ContDiffOn ℝ ∞ χ S ∧ ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) S ∧
      FullChordJet χ (fun z : Point ↦ χInf z.2) (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let v := planarGaugePullbackCenter W forward u.map
  let χ := stripMap (compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix))
  let χInf := movingContinuationFrozenFeature forward v F out
  let μ (s : ℝ) := Real.exp (-r * |s|)
  let l (z : Point) := c (stripParameter z.1)
  let lInf (_ : Point) := (if out = true then (-2 : ℝ) else 2)
  let t (z : Point) := (chordParameter z.2 : ℝ)
  let p := i ∘ stripMap v
  let pInf (z : Point) := i (v (side out,chordParameter z.2))
  let m (z : Point) := taperedGaugeClock forward (stripParameter z.1,chordParameter z.2)
  let mInf (z : Point) := frozenTaperedGaugeClock forward out z.2
  obtain ⟨hpInf,hpJ⟩ := movingContinuation_rawCentre_fullChordJet W forward u out x₀ hEnd hFace
  have hp : ContDiffOn ℝ ∞ p S := ((i).contMDiff.comp_contMDiffOn
    (planarGaugePullbackCenter_smooth W forward u.map u.smooth)).contDiffOn
  have hl : ContDiffOn ℝ ∞ l S := by
    have H : l = fun z : Point ↦ continuationBoundedLength 1 z.1 := funext fun z ↦ hc z.1
    rw [H]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hlJ : FullChordJet l lInf (tail out) μ := by
    simpa only [l,hc,lInf,μ,show (1 : ℝ) + 1 = 2 by norm_num] using
      fullChordJet_continuationBoundedLength out (R := 1) zero_le_one μ (fun _ ↦ Real.exp_nonneg _)
  have ht : ContDiffOn ℝ ∞ t S :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hm : ContDiffOn ℝ ∞ m S := contDiffOn_taperedGaugeClock forward
  have hmInf : ContDiffOn ℝ ∞ mInf S :=
    ((contDiff_const.sub contDiff_snd).mul contDiff_const).contDiffOn
  have hmJ := fullChordJet_taperedGaugeClock forward out μ (fun _ ↦ Real.exp_nonneg _)
  have hfJ := hpJ.prodMk hF (hp.differentiableOn (by simp)) (hpInf.differentiableOn (by simp))
    (F.matrix_smooth.differentiableOn (by simp)) (hFInf.differentiableOn (by simp))
  have hB := ht.prodMk (hp.prodMk F.matrix_smooth)
  have hBInf := ht.prodMk (hpInf.prodMk hFInf)
  have hBJ := (FullChordJet.refl t (tail out) μ (fun _ ↦ Real.exp_nonneg _)).prodMk hfJ
    (ht.differentiableOn (by simp)) (ht.differentiableOn (by simp))
    ((hp.prodMk F.matrix_smooth).differentiableOn (by simp)) ((hpInf.prodMk hFInf).differentiableOn (by simp))
  have hLm := hl.prodMk ht
  have hLInf : ContDiffOn ℝ ∞ lInf S := contDiffOn_const
  have hLmInf := hLInf.prodMk ht
  have hLmJ := hlJ.prodMk (FullChordJet.refl t (tail out) μ (fun _ ↦ Real.exp_nonneg _))
    (hl.differentiableOn (by simp)) (hLInf.differentiableOn (by simp))
    (ht.differentiableOn (by simp)) (ht.differentiableOn (by simp))
  have hRest := hm.prodMk hB
  have hRestInf := hmInf.prodMk hBInf
  have hRj := hmJ.prodMk hBJ (hm.differentiableOn (by simp)) (hmInf.differentiableOn (by simp))
    (hB.differentiableOn (by simp)) (hBInf.differentiableOn (by simp))
  have hFull := hLmJ.prodMk hRj (hLm.differentiableOn (by simp)) (hLmInf.differentiableOn (by simp))
    (hRest.differentiableOn (by simp)) (hRestInf.differentiableOn (by simp))
  -- The genuine width clock is clamped only in the compact carrier.
  -- On the whole closed physical strip its germ equals bare time.
  let a (z : Point) := ((lInf z,t z),(mInf z,t z,pInf z,F.matrix (side out,chordParameter z.2)))
  have hA (z : Point) (hz : z ∈ S) : a z = χInf z.2 := by
    change (((if out = true then (-2 : ℝ) else 2),(chordParameter z.2 : ℝ)),_) = _
    rw [show (chordParameter z.2 : ℝ) = z.2 from congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
    rfl
  refine ⟨hLm.prodMk hRest, (hLmInf.prodMk hRestInf).congr (fun z hz ↦ (hA z hz).symm), ?_⟩
  apply hFull.congr
  · exact Eventually.of_forall fun _ _ _ ↦ ⟨rfl,EventuallyEq.rfl⟩
  · refine Eventually.of_forall fun s t ht ↦ ⟨hA (s,t) ht,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hA z hz

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
