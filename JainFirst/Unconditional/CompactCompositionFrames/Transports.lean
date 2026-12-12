module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Assembly
public import JainFirst.Unconditional.CompactCompositionFrames.FlowJets
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransportContinuity

/-! Certified orthogonal transports along the two complete fixed pieces give a family in the straightened coordinates of the shared chord. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {D : Type} [Fintype D]
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)


variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {P : StripData form} {L₀ L₁ : Set (D → UnitSphere)} {γ : C(ChordInterval, D → UnitSphere)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (C : ChordFlowCoordinates P L₀ L₁ γ V)
  (F : AmbientFlow C) (a b : C(ChordInterval × ChordInterval,D → UnitSphere))

include F in
theorem raw_transports
    (ha : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap a) S₀)
    (hb : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap b) S₀)
    (he : ∀ t, a (chordFinish,t) = γ t) (hf : ∀ t, b (chordStart,t) = γ t)
    {Ba Bb : ℝ}
    (hBa : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap a w)) S₀ z‖ ≤ Ba)
    (hBb : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap b w)) S₀ z‖ ≤ Bb) :
    ∃ (Ta : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC a) d))
      (Tb : ∀ d, SphereStripTransport (stripSphereCoordinate (C.straightC b) d)),
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC a) d) (Ta d).matrix) ∧
      (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (C.straightC b) d) (Tb d).matrix) ∧
      ∃ Bp Bm : ℝ, 0 ≤ Bp ∧ 0 ≤ Bm ∧ ∀ᶠ T in atTop,
        (∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap (splice C a b T) w)) S₀ z‖ ≤ Bp) ∧
        ∃ M : C(Square,D → M₃), RawLaws Ta Tb (γ chordStart)
          (fun t ↦ C.straightC (splice C a b t)) T M ∧
        ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap M) S₀ z‖ ≤ Bm := by
  classical
  let Y := fun T ↦ C.straightC (splice C a b T)
  have hc : HeldCut C (C.straightC a) (C.straightC b) Y :=
    straightened_cut C a b ha hb he hf
  have ea (t) : C.straightC a (chordFinish,t) = γ chordStart := by
    change C.back (t : ℝ) (a (chordFinish,t)) = _
    rw [he, C.back_chord]
  have eb (t) : C.straightC b (chordStart,t) = γ chordStart := by
    change C.back (t : ℝ) (b (chordStart,t)) = _
    rw [hf, C.back_chord]
  obtain ⟨Ba',ha'⟩ := F.exists_straight_bound a ha hBa
  obtain ⟨Bb',hb'⟩ := F.exists_straight_bound b hb hBb
  obtain ⟨B,hB⟩ := held_jet incl hc ea eb (straightened_smooth C a ha)
    (straightened_smooth C b hb) (Ba := Ba') (Bb := Bb')
    (fun z hz ↦ by rw [straightened_jet C a incl hz]; exact ha' z hz)
    (fun z hz ↦ by rw [straightened_jet C b incl hz]; exact hb' z hz)
  have hj : ∀ᶠ T in atTop, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ incl (C.straight (splice C a b T) w)) S₀ z‖ ≤ B := by
    filter_upwards [hB] with T ht
    intro z hz
    rw [← straightened_jet C _ incl hz]
    exact ht z hz
  have hg := eventually_good C a b ha hb he hf
  have hN : ∀ᶠ T in atTop, NeckSplice (Y T) (C.straightC a) (C.straightC b) (2 * T) 0 := by
    filter_upwards [hg,held_exterior hc] with T ht hx
    refine ⟨fun q hq ↦ ?_,fun q hq ↦ ?_,fun d ↦ ?_⟩
    · rw [show 2 * T / 2 - 0 = T by ring]
      rw [zero_sub] at hq
      exact hx.2.1 q hq
    · rw [show -(2 * T / 2) - 0 = -T by ring]
      rw [zero_add] at hq
      exact hx.2.2 q hq
    · refine ((rawProj d).contDiff.comp_contDiffOn
        (contDiffOn_straight_ambient C incl _ ht.smooth)).congr fun z hz ↦ ?_
      simp only [Function.comp_apply, Y, rawProj_sphereIncl, C.stripMap_straightC _ hz]
  have hπ := rawProjBound_nonneg D
  have hY : ∀ᶠ T in atTop, ∀ d, ∀ z ∈ S₀,
      ‖fderivWithin ℝ (fun w ↦ rawPt (stripMap (Y T) w d)) S₀ z‖ ≤ rawProjBound D * B := by
    filter_upwards [hg,hj] with T ht hjT
    exact fun d z hz ↦ (norm_fderivWithin_straightC_raw_le C _ ht.smooth d hz).trans
      (mul_le_mul (norm_rawProj_le d) (hjT z hz) (norm_nonneg _) hπ)
  choose Ta hTa using fun d ↦
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C a ha d)
  choose Tb hTb using fun d ↦
    exists_sphereStripTransport_certified _ (straightC_coordinate_smooth C b hb d)
  obtain ⟨Bm,hBm,hM⟩ := exists_centered_raw_family hTa hTb
    (straightC_coordinate_smooth C a ha) (straightC_coordinate_smooth C b hb)
    (Ba := rawProjBound D * Ba') (Bb := rawProjBound D * Bb')
    (fun d z hz ↦ (norm_fderivWithin_straight_raw_le C a ha d hz).trans
      (mul_le_mul (norm_rawProj_le d) (ha' z hz) (norm_nonneg _) hπ))
    (fun d z hz ↦ (norm_fderivWithin_straight_raw_le C b hb d hz).trans
      (mul_le_mul (norm_rawProj_le d) (hb' z hz) (norm_nonneg _) hπ))
    ea eb Y hN (held_neck_close hc ea eb) hY
  obtain ⟨K,hK,h⟩ := F.exists_unstraight_bound
  refine ⟨Ta,Tb,hTa,hTb,K * (1 + max B 0),Bm,by positivity,hBm,?_⟩
  filter_upwards [hg,hj,hM] with T ht hjT hm
  refine ⟨fun z hz ↦ ?_,hm⟩
  have hd := (contDiffOn_straight_ambient C incl _ ht.smooth).differentiableOn (by simp) z hz
  exact (h _ z hz hd).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right ((hjT z hz).trans (le_max_left B 0)) 1) hK)

end JainFirst.Unconditional.CompactCompositionFrames
