module

public import JainFirst.Pairwise.MixedStageRotationChartTransition
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Pairwise.MixedStageRotationChartTransition
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.Strip
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.NativeInterface.V2.Application

/-!
# End first-jet estimates for the mixed-stage rotation chart frame

At its limiting chord, the geometric frame is invertible. Smoothness
of the direct and inverse transition at this value transports the genuine
decay of both physical features at their original rate.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V E W : Type} [Fintype E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (G : Graph V E) (axes : Dart E → Vec3)
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "v" => chordFlowStraightenedMap
  (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)) u

/-- The direct and inverse actual chart transitions inherit the full
first-jet decay of the certified rotation comparison. -/
theorem exists_mixedStageRotationChartTransition_end_C1
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, v (side positive, t) = a)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (haψ : a ∈ ψ.source)
    (χ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞) (haχ : a ∈ χ.source)
    (h0 : χ a = 0)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    (hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s) {C : ℝ} (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      stripMap v (s, t) ∈ χ.source ∧
      ‖χ (stripMap v (s, t))‖ + ‖fderivWithin ℝ (χ ∘ stripMap v) S (s, t)‖ ≤ C * ρ s) :
    let f := fun z : Point ↦ mixedStageRotationChartParameter G axes u T
      (stripParameter z.1, chordParameter z.2)
    let M := mixedStageRotationChartTransition G axes u ψ
    let p₀ := mixedStageRotationChartParameter G axes u T (side positive, stripTransportMidpoint)
    let K := fun z ↦ (M (f z)).inverse
    ∃ B > 0, ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖M (f (s, t)) - M p₀‖ + ‖fderivWithin ℝ (M ∘ f) S (s, t)‖ +
      ‖K (s, t) - (M p₀).inverse‖ + ‖fderivWithin ℝ K S (s, t)‖ ≤ B * ρ s := by
  let q₀ : ChordInterval × ChordInterval := (side positive, stripTransportMidpoint)
  let p₀ := mixedStageRotationChartParameter G axes u T q₀
  let M := mixedStageRotationChartTransition G axes u ψ
  let R := fun z : Point ↦ fun d : D ↦ ofLp (stripMap v z d : Vec3)
  let J := stripMap T.matrixMap
  let f := fun z : Point ↦ (R z, J z)
  have hu := chordFlowStraightenedMap_smooth (sphereProductForm_isSymplectic D).isNondegenerate u
  obtain ⟨_, B, hB, hTail⟩ := T.exists_certified_end_C1_of_chart hCert hu positive ha
    χ haχ h0 hρ hρ₀ hC hProfile
  have hR : ContDiffOn ℝ ∞ R S := by
    apply contDiffOn_pi.2
    intro d
    have hd : ContMDiff Iₛ (𝓡 2) ∞ (fun q : P ↦ q d) := contMDiff_apply (i := d)
    exact ((contMDiff_unitSphere_raw.comp hd).comp_contMDiffOn hu).contDiffOn
  have hJ : ContDiffOn ℝ ∞ J S := T.matrixMap_smooth
  have h₀ : p₀ = ((fun d : D ↦ ofLp (a d : Vec3)), T.matrixMap q₀) := by
    change ((fun d : D ↦ ofLp (v q₀ d : Vec3)), T.matrixMap q₀) = _
    have he : v q₀ = a := ha stripTransportMidpoint
    rw [he]
  have hf : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ f S (s, t) ∧
        ‖f (s, t) - p₀‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ B * ρ s := by
    filter_upwards [hTail] with s hs
    intro t ht
    let z : Point := (s, t)
    have hdR := hR.differentiableOn (by simp) z ht
    have hdJ := hJ.differentiableOn (by simp) z ht
    have hD : fderivWithin ℝ f S z = (fderivWithin ℝ R S z).prod (fderivWithin ℝ J S z) :=
      hdR.fderivWithin_prodMk hdJ (uniqueDiffOn_closedStrip z ht)
    have hTail' : ‖R z - (fun d : D ↦ ofLp (a d : Vec3))‖ + ‖fderivWithin ℝ R S z‖ +
        ‖J z - T.matrixMap q₀‖ + ‖fderivWithin ℝ J S z‖ ≤ B * ρ s := hs t ht
    refine ⟨hdR.prodMk hdJ, ?_⟩
    change ‖f z - p₀‖ + ‖fderivWithin ℝ f S z‖ ≤ B * ρ s
    rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def, h₀]
    change max ‖R z - (fun d : D ↦ ofLp (a d : Vec3))‖ ‖J z - T.matrixMap q₀‖ +
      max ‖fderivWithin ℝ R S z‖ ‖fderivWithin ℝ J S z‖ ≤ _
    have hV := max_le (le_add_of_nonneg_right (norm_nonneg (J z - T.matrixMap q₀)))
      (le_add_of_nonneg_left (norm_nonneg (R z - (fun d : D ↦ ofLp (a d : Vec3)))))
    have hD := max_le (le_add_of_nonneg_right (norm_nonneg (fderivWithin ℝ J S z)))
      (le_add_of_nonneg_left (norm_nonneg (fderivWithin ℝ R S z)))
    exact (add_le_add hV hD).trans (by linarith)
  have hq₀ : v q₀ ∈ ψ.source := (ha stripTransportMidpoint).symm ▸ haψ
  have hM : ContDiffAt ℝ 1 M p₀ :=
    (contDiffAt_mixedStageRotationChartTransition G axes u T ψ q₀ hq₀).of_le (by simp)
  have hInv : (M p₀).IsInvertible := by
    let e := (T.tangentFromModel q₀).trans (partialChartFrame ψ (v q₀) hq₀)
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro a
    exact (mixedStageRotationChartTransition_eq G axes u T ψ q₀ hq₀ a).symm
  obtain ⟨B₀, hB₀, hMtail⟩ := exists_closedStrip_tail_C1_comp M hM hρ hB hf
  obtain ⟨B₁, hB₁, hItail⟩ := exists_closedStrip_tail_C1_comp (fun p ↦ (M p).inverse)
    (hM.clm_inverse hInv) hρ hB hf
  refine ⟨B₀ + B₁, add_pos hB₀ hB₁, ?_⟩
  filter_upwards [hMtail, hItail] with s hM hI
  intro t ht
  change ‖M (f (s, t)) - M p₀‖ + ‖fderivWithin ℝ (M ∘ f) S (s, t)‖ +
      ‖(M (f (s, t))).inverse - (M p₀).inverse‖ +
      ‖fderivWithin ℝ ((fun p ↦ (M p).inverse) ∘ f) S (s, t)‖ ≤ (B₀ + B₁) * ρ s
  have h := add_le_add (hM t ht) (hI t ht)
  simpa only [add_assoc, ← add_mul] using h

end JainFirst.Pairwise
