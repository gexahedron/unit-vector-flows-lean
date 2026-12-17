module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound
public import JainFirst.Pairwise.NativeSelectedContinuationSectionMovingFrame
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
public import JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2TraceBound

/-! The global first-jet budget for the displaced physical continuation-tube
features. All map-side bounds start from the original solution's recorded
end jets, at its unchanged δ. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2 Unconditional.ContinuationEndJets

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "E" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Base" => CobordismFixedBoundaryFeatures E A
local notation "Feature" => (Point × (ℝ × Base))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- First-jet budget of a single actual finite background feature for the
moving tube. The components are its compactified source clock, taper,
physical center and the same bounded ambient frame used to build that tube. -/
theorem exists_planarGauge_movingFeature_firstJetBound
    {form : SmoothTwoForm I M} {data : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip data lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ)
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u.map))
    {BF : ℝ} (hBF : 0 ≤ BF)
    (hFrame : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ BF)
    (c : C(ChordInterval, ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s) :
    let v := planarGaugePullbackCenter W forward u.map
    let f := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
    ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B := by
  dsimp only
  let v := planarGaugePullbackCenter W forward u.map
  let t : C(Square, ℝ) := ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let ℓ : C(Square, ℝ) := ⟨fun q ↦ c q.1, c.continuous.comp continuous_fst⟩
  let r : C(Square, ℝ) := ⟨taperedGaugeClock forward, continuous_taperedGaugeClock forward⟩
  let p : C(Square, A) := ⟨i ∘ u.map, (i).contMDiff.continuous.comp u.map.continuous⟩
  have pSmooth : ContDiffOn ℝ ∞ (stripMap p) Floer.closedStrip :=
    ((i).contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have tSmooth : ContDiffOn ℝ ∞ (stripMap t) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have heq : stripMap ℓ = fun z : Point ↦ continuationBoundedLength 1 z.1 :=
    funext fun z ↦ hc z.1
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    rw [heq]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have rSmooth : ContDiffOn ℝ ∞ (stripMap r) Floer.closedStrip := contDiffOn_taperedGaugeClock forward
  obtain ⟨BP, hBP, hP⟩ :=
    global_firstJet_bound_of_continuationStripFullEndJets hEnd i (i).contMDiff
  obtain ⟨BR, hBR, hRbound⟩ := exists_taperedGaugeClock_firstJetBound forward
  obtain ⟨BL, hBL, hL⟩ := exists_continuationBoundedLength_firstJetBound
  have ht (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap t) Floer.closedStrip z‖ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap t) L Floer.closedStrip z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip z hz)]
  obtain ⟨BA, hBA, hA⟩ := exists_nativeContinuation_prodMk_firstJetBound r p
    rSmooth pSmooth hBR hBP hRbound hP
  let m (q : ℝ × A) := planarGaugeAmbientMotion W (-q.1) q.2
  have hm : ContDiff ℝ ∞ m := (contDiff_planarGaugeAmbientMotion W).comp
    (contDiff_fst.neg.prodMk contDiff_snd)
  let vA := (⟨m, hm.continuous⟩ : C(ℝ × A, A)).comp (r.prodMk p)
  have hvA (q : Square) : vA q = i (v q) :=
    planarGaugeAmbientMotion_inclusion W (-taperedGaugeClock forward q) (u.map q)
  have vASmooth : ContDiffOn ℝ ∞ (stripMap vA) Floer.closedStrip :=
    hm.comp_contDiffOn (rSmooth.prodMk pSmooth)
  obtain ⟨Bv, hBv, hV⟩ := exists_nativeContinuation_comp_firstJetBound (r.prodMk p) m hm
    (rSmooth.prodMk pSmooth) hBA hA
  obtain ⟨Bvf, hBvf, hvf⟩ := exists_nativeContinuation_prodMk_firstJetBound vA F.matrix
    vASmooth F.matrix_smooth hBv hBF hV hFrame
  let b := t.prodMk (vA.prodMk F.matrix)
  have hb : b = cobordismFixedBoundaryFeature i v F.matrix := by
    apply ContinuousMap.ext
    intro q
    change ((q.2 : ℝ), vA q, F.matrix q) = ((q.2 : ℝ), i (v q), F.matrix q)
    rw [hvA]
  obtain ⟨Bb, hBb, hB⟩ := exists_nativeContinuation_prodMk_firstJetBound t (vA.prodMk F.matrix)
    tSmooth (vASmooth.prodMk F.matrix_smooth) (norm_nonneg _) hBvf ht hvf
  obtain ⟨Bc, hBc, hC⟩ := exists_nativeContinuation_prodMk_firstJetBound ℓ t
    ℓSmooth tSmooth hBL (norm_nonneg _) (by rwa [heq]) ht
  obtain ⟨Brb, hBrb, hRb⟩ := exists_nativeContinuation_prodMk_firstJetBound r b
    rSmooth (tSmooth.prodMk (vASmooth.prodMk F.matrix_smooth)) hBR hBb hRbound hB
  have hCombined : (ℓ.prodMk t).prodMk (r.prodMk b) = compactContinuationPhysicalFeature forward c
      (cobordismFixedBoundaryFeature i v F.matrix) := by
    rw [← hb]
    apply ContinuousMap.ext
    intro q
    rfl
  rw [← hCombined]
  exact exists_nativeContinuation_prodMk_firstJetBound (ℓ.prodMk t) (r.prodMk b)
    (ℓSmooth.prodMk tSmooth) (rSmooth.prodMk (tSmooth.prodMk (vASmooth.prodMk F.matrix_smooth)))
    hBc hBrb hC hRb

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
