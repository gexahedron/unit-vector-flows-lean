module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout

/-! The actual normalized equation defines one local branch in the
nonlinear Sobolev boundary space itself. Its uniqueness can be applied
directly to compactness sequences of smooth physical discs. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

/-- The physical weak equation with its exact boundary trace and
complementary-factor contact pins. -/
def TrinePinnedWeakEquation (i : Fin 3) (A : TrineWeakCorrection T) (hA : Continuous A)
    (a : TrineSplitPlane) (t : T) (u : boundaryMapSet hq (triangleChartLagrangian i)) : Prop :=
  parametricDiscDbar hq A hA (t, u.val) = 0 ∧
    markedBoundaryReadout i (representativeL hq u.val (circleInclusion 1) - triangleDiscCoordinates i 1) = a ∧
    markedCentreContact i (representativeL hq u.val ⟨0, by simp⟩) = 0

private theorem normalizedEquation_iff_trinePinnedWeakEquation (i : Fin 3)
    (e : OpenPartialHomeomorph (TrineWeakDomain hq i) (boundaryMapSet hq (triangleChartLagrangian i)))
    (he : e 0 = triangleBoundaryDisc hq i)
    (A : TrineWeakCorrection T) (hA : Continuous A) (a : TrineSplitPlane) (t : T) (v : TrineWeakDomain hq i) :
    normalizedTrineWeakEquation hq i e A hA (t, v) = (0, (a, 0)) ↔
      TrinePinnedWeakEquation hq i A hA a t (e v) := by
  let z : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  have hD : triangleDiscCoordinates i 0 = 0 := by simp [triangleDiscCoordinates]
  have hR : (normalizedTrineWeakEquation hq i e A hA (t, v)).2.2 =
      (- (markedCentreContact i (representativeL hq (e v).val z)).im,
        (markedCentreContact i (representativeL hq (e v).val z)).re) := by
    let d := markedCentreContact i (representativeL hq ((e v).val - (e 0).val) z)
    change (-d.im, d.re) = _
    simp only [d, he, map_sub, ContinuousMap.sub_apply, triangleBoundaryDisc,
      representativeL_triangleDiscSobolev, z, hD, sub_zero]
  have hzero (w : ℂ) : (-w.im, w.re) = (0 : ℝ × ℝ) ↔ w = 0 := by
    constructor
    · intro h
      exact Complex.ext (congrArg Prod.snd h) (neg_eq_zero.1 (congrArg Prod.fst h))
    · rintro rfl
      simp
  rw [Prod.ext_iff, Prod.ext_iff, normalizedTrineWeakEquation_first_readout hq i e he, hR, hzero]
  rfl

/-- The actual weak branch is continuous at the reference disc and
locally unique in the ambient nonlinear boundary-map topology. -/
theorem exists_trinePinnedWeakBranch [CompleteSpace T] (i : Fin 3) (A : TrineWeakCorrection T) (hA : ContDiff ℝ 1 A)
    (hA₀ : ∀ x, A (0, x) = 0) (a : T → TrineSplitPlane) (ha : ContDiffAt ℝ 1 a 0) (ha₀ : a 0 = 0) :
    ∃ x : T → boundaryMapSet hq (triangleChartLagrangian i), x 0 = triangleBoundaryDisc hq i ∧
      ContinuousAt x 0 ∧ (∀ᶠ t in 𝓝 (0 : T), TrinePinnedWeakEquation hq i A hA.continuous (a t) t (x t)) ∧
      ∀ᶠ p in 𝓝 ((0 : T), triangleBoundaryDisc hq i),
        TrinePinnedWeakEquation hq i A hA.continuous (a p.1) p.1 p.2 ↔ x p.1 = p.2 := by
  obtain ⟨e, ξ, hξS, he, hξ, hξC, hsol, huni⟩ :=
    exists_normalizedTrineWeak_branch hq i A hA hA₀ a ha ha₀
  let x := e ∘ ξ
  have hx : x 0 = triangleBoundaryDisc hq i := by
    change e (ξ 0) = _
    rw [hξ, he]
  have hξT : triangleBoundaryDisc hq i ∈ e.target := by rw [← he]; exact e.map_source hξS
  have hξs : e.symm (triangleBoundaryDisc hq i) = 0 := by rw [← he, e.left_inv hξS]
  have hxC : ContinuousAt x 0 := (e.continuousAt (hξ.symm ▸ hξS)).comp hξC.continuousAt
  let Y : Type := boundaryMapSet hq (triangleChartLagrangian i)
  let b : T × Y := (0, triangleBoundaryDisc hq i)
  have hfst : Tendsto (Prod.fst : T × Y → T) (𝓝 b) (𝓝 0) := continuous_fst.continuousAt
  have hsnd : Tendsto (Prod.snd : T × Y → Y) (𝓝 b) (𝓝 (triangleBoundaryDisc hq i)) :=
    continuous_snd.continuousAt
  have hi : Tendsto (fun p : T × boundaryMapSet hq (triangleChartLagrangian i) ↦ (p.1, e.symm p.2))
      (𝓝 (0, triangleBoundaryDisc hq i)) (𝓝 (0, 0)) := by
    have h := hfst.prodMk_nhds ((e.continuousAt_symm hξT).tendsto.comp hsnd)
    rwa [hξs] at h
  have htarget : ∀ᶠ p : T × boundaryMapSet hq (triangleChartLagrangian i) in 𝓝 (0, triangleBoundaryDisc hq i),
      p.2 ∈ e.target := hsnd.eventually (e.open_target.mem_nhds hξT)
  have hsource : ∀ᶠ p : T × boundaryMapSet hq (triangleChartLagrangian i) in 𝓝 (0, triangleBoundaryDisc hq i),
      ξ p.1 ∈ e.source := hfst.eventually (hsol.mono fun _ h ↦ h.1)
  refine ⟨x, hx, hxC, ?_, ?_⟩
  · exact hsol.mono fun t h ↦ (normalizedEquation_iff_trinePinnedWeakEquation hq i e he A
      hA.continuous (a t) t (ξ t)).1 h.2
  · filter_upwards [hi.eventually huni, htarget, hsource] with p hp hpt hps
    have h := (normalizedEquation_iff_trinePinnedWeakEquation hq i e he A hA.continuous
      (a p.1) p.1 (e.symm p.2)).symm.trans hp
    rw [e.right_inv hpt] at h
    refine h.trans ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · exact (congrArg e heq).trans (e.right_inv hpt)
    · exact (e.left_inv hps).symm.trans (congrArg e.symm heq)

end JainFirst.PaperFaithful.Pearl2
