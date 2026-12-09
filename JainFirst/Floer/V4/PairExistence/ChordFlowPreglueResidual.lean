module

public import JainFirst.Floer.V4.PairExistence.ChordFlowPregluing
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowResidual
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
public import JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.Native.BlockG2NeckLinearization
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.StripGluingSmooth
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-! The native pregluing residual on its cutoff window is the
coordinate residual of the actual spliced chart values. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open TauCeti.Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

abbrev chordPreglueBuffer : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
abbrev chordPreglueWindow : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] {form : SmoothTwoForm I M} (A : StripData form) (hω : form.IsSymplectic)
  {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
  (u : Strip A middle output) (v : Strip A input middle)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Bnd" => Set.prod (univ : Set ℝ) Width
local notation "Space" => 𝓘(ℝ,Point)
local notation "UL" => stripMap (chordFlowStraightenedMap hω.isNondegenerate u)
local notation "VR" => stripMap (chordFlowStraightenedMap hω.isNondegenerate v)

/-- Literal TauCeti cutoff interpolation in the common chord chart. -/
@[expose] def chordFlowChartPreglueCoordinate (R : ℝ) : Point → E :=
  preglue (fun _ ↦ 0) (ψ ∘ UL) (ψ ∘ VR) R

local notation "ξ" => chordFlowChartPreglueCoordinate A hω u v ψ

/-- On the buffered neck, both actual translated maps are read in the
same chart and their interpolation lies in an arbitrarily small ball. -/
theorem eventually_chordFlowPreglue_coordinate_buffer
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ R in atTop, ∀ z ∈ chordPreglueBuffer,
      UL (z + (R,0)) ∈ ψ.source ∧ VR (z - (R,0)) ∈ ψ.source ∧
        ξ R z ∈ ball 0 r := by
  have hU := chordFlowStraightened_tendsto_end hω u false
  have hV := chordFlowStraightened_tendsto_end hω v true
  filter_upwards [StripGluing.eventually_commonChart_neck
    ψ.toOpenPartialHomeomorph hx hzero hU hV (half_pos hr)] with R hR
  intro z hz
  obtain ⟨hu,hv,hu',hv'⟩ := hR z hz
  refine ⟨hu,hv,?_⟩
  rw [mem_ball_zero_iff]
  have hnorm := norm_preglue_sub_le (x := fun _ ↦ (0 : E)) (u := ψ ∘ UL) (v := ψ ∘ VR) (R := R) (z := z)
  simp only [Function.comp_apply, sub_zero] at hnorm
  have hUL : ‖ψ (UL (z + (R,0)))‖ < r / 2 := hu'
  have hVR : ‖ψ (VR (z - (R,0)))‖ < r / 2 := hv'
  exact hnorm.trans_lt (by linarith only [hUL,hVR])

omit [I.Boundaryless] in
/-- The literal neck coordinates are smooth up to both side traces. -/
theorem chordFlowPreglue_coordinate_smoothOn_buffer (R : ℝ)
    (hSource : ∀ z ∈ chordPreglueBuffer, UL (z + (R,0)) ∈ ψ.source ∧
      VR (z - (R,0)) ∈ ψ.source) :
    ContDiffOn ℝ ∞ (ξ R) chordPreglueBuffer := by
  have huR : ContMDiffOn Space I ∞ (fun z ↦ UL (z + (R,0))) chordPreglueBuffer :=
    (chordFlowStraightenedMap_smooth hω.isNondegenerate u).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ by
        change (z + (R,0)).2 ∈ Width
        simpa only [Prod.snd_add,add_zero] using hz.2)
  have hvR : ContMDiffOn Space I ∞ (fun z ↦ VR (z - (R,0))) chordPreglueBuffer :=
    (chordFlowStraightenedMap_smooth hω.isNondegenerate v).comp
      (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn
      (fun z hz ↦ by
        change (z - (R,0)).2 ∈ Width
        simpa only [Prod.snd_sub,sub_zero] using hz.2)
  have hu := (ψ.contMDiffOn.comp huR fun z hz ↦ (hSource z hz).1).contDiffOn
  have hv := (ψ.contMDiffOn.comp hvR fun z hz ↦ (hSource z hz).2).contDiffOn
  have hEq : ξ R = fun z : Point ↦ pregluingCutoff z.1 • ψ (UL (z + (R,0))) +
      pregluingCutoff (-z.1) • ψ (VR (z - (R,0))) := by
    funext z
    simp only [chordFlowChartPreglueCoordinate,preglue,Function.comp_apply,sub_zero,zero_add]
  rw [hEq]
  exact ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn.smul hu).add
    ((contDiff_pregluingCutoff.comp contDiff_fst.neg).contDiffOn.smul hv)

omit [I.Boundaryless] in
set_option maxHeartbeats 3100000 in
/-- Exponential first-jet control for the actual interpolation on
the fixed neck, using the within-strip derivative bounds on the ends. -/
theorem eventually_chordFlowPreglue_coordinate_neck_C1_le_exp {κ K : ℝ}
    (hκ : 0 < κ) (hK : 0 < K)
    (hu : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Width, UL (s,t) ∈ ψ.source ∧
      ‖ψ (UL (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ UL) closedStrip (s,t)‖ ≤ K * Real.exp (-(κ*s)))
    (hv : ∀ᶠ s : ℝ in atBot, ∀ t ∈ Width, VR (s,t) ∈ ψ.source ∧
      ‖ψ (VR (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ VR) closedStrip (s,t)‖ ≤ K * Real.exp (κ*s)) :
    ∃ C > 0, ∀ᶠ R in atTop, ∀ z ∈ chordPreglueWindow,
      ‖ξ R z‖ + ‖fderiv ℝ (ξ R) z‖ ≤ C * Real.exp (-(κ*R)) := by
  have hstrip : closedStrip = Bnd := by
    ext z
    exact ⟨fun hz ↦ ⟨mem_univ _,hz⟩,fun hz ↦ hz.2⟩
  have hdu : ∀ᶠ s in atTop, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (ψ ∘ UL) Bnd (s,t) ∧
        ‖(ψ ∘ UL) (s,t)‖ + ‖fderivWithin ℝ (ψ ∘ UL) Bnd (s,t)‖ ≤ K * Real.exp (-(κ*s)) := by
    filter_upwards [hu] with s hs t ht
    refine ⟨?_,by simpa only [Function.comp_apply,← hstrip] using (hs t ht).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (ψ.mdifferentiableAt (by simp) (hs t ht).1).comp_mdifferentiableWithinAt
    simpa only [← hstrip] using
      (chordFlowStraightenedMap_smooth hω.isNondegenerate u).mdifferentiableOn (by simp) (s,t) ht
  have hdv : ∀ᶠ s in atBot, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (ψ ∘ VR) Bnd (s,t) ∧
        ‖(ψ ∘ VR) (s,t)‖ + ‖fderivWithin ℝ (ψ ∘ VR) Bnd (s,t)‖ ≤ K * Real.exp (κ*s) := by
    filter_upwards [hv] with s hs t ht
    refine ⟨?_,by simpa only [Function.comp_apply,← hstrip] using (hs t ht).2⟩
    apply MDifferentiableWithinAt.differentiableWithinAt
    apply (ψ.mdifferentiableAt (by simp) (hs t ht).1).comp_mdifferentiableWithinAt
    simpa only [← hstrip] using
      (chordFlowStraightenedMap_smooth hω.isNondegenerate v).mdifferentiableOn (by simp) (s,t) ht
  exact JainFirst.Native.BlockG2.preglue_C1_of_within_tails hK hκ hdu hdv

omit [I.Boundaryless] in
/-- The actual physical neck is the time-forward stationary tube
evaluated on the explicit interpolated coordinate. -/
theorem chordFlowPreglue_eq_tube_of_buffer (R : ℝ) {z : Point}
    (hu : UL (z + (R,0)) ∈ ψ.source) (hv : VR (z - (R,0)) ∈ ψ.source) :
    chordFlowChartPreglue A hω u v ψ R z = chordFlowChartTube A ψ (z.2,ξ R z) := by
  unfold chordFlowChartPreglue chordFlowChartPreglueStraight chordFlowChartTube
  rw [StripGluing.chartPreglue_eq_inverse _ _ _ hu hv]
  rfl

omit [I.Boundaryless] in
set_option maxHeartbeats 3800000 in
/-- In the actual stationary tube frame the literal native CR residual
is the chart CR residual whenever the pulled structure at the point is
the indicated reference structure. -/
theorem chordFlowPreglue_neckResidual (R : ℝ) (m : C(Square,M))
    (hmap : EqOn (stripMap m) (chordFlowChartPreglue A hω u v ψ R) closedStrip)
    (hBuffer : ∀ z ∈ chordPreglueBuffer,
      UL (z + (R,0)) ∈ ψ.source ∧ VR (z - (R,0)) ∈ ψ.source ∧ ξ R z ∈ ψ.target)
    {z : Point} (hz : z ∈ chordPreglueWindow)
    (hT : ξ R z ∈ ψ.target) (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ a : E, chordFlowPulledStructure A hω.isNondegenerate (ψ.symm (ξ R z)) z.2 a =
      J.toEndomorphism (ψ.symm (ξ R z)) a) :
    chordFlowChartTubeFrame A hω.isNondegenerate ψ z.2 (ξ R z) hT (stripResidual A m z) =
      fderiv ℝ (ξ R) z (1,0) + J.chartPushforward ψ.toOpenPartialHomeomorph (ξ R z)
        (fderiv ℝ (ξ R) z (0,1)) := by
  let U : Set Point := Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1
  have hUO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hSub : U ⊆ chordPreglueBuffer := fun _ hb ↦ ⟨Ioo_subset_Icc_self hb.1,Ioo_subset_Icc_self hb.2⟩
  have hUz : z ∈ U := ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
  have hNear : U ∈ 𝓝 z := hUO.mem_nhds hUz
  let moved := ψ.symm ∘ ξ R
  have hξ := chordFlowPreglue_coordinate_smoothOn_buffer A hω u v ψ R
    (fun w hw ↦ ⟨(hBuffer w hw).1,(hBuffer w hw).2.1⟩)
  have hd : MDifferentiableAt Space I moved z := by
    have hD := ((hξ.mono hSub).contDiffAt hNear).contMDiffAt.mdifferentiableAt (by simp)
    exact (ψ.symm.mdifferentiableAt (by simp) hT).comp z hD
  have hEq : (fun w : Point ↦ chordFlow A 0 w.2 (moved w)) =ᶠ[𝓝 z] stripMap m := by
    filter_upwards [hNear] with w hw
    have hB := hBuffer w (hSub hw)
    have hC : w ∈ closedStrip := Ioo_subset_Icc_self hw.2
    rw [hmap hC,chordFlowPreglue_eq_tube_of_buffer A hω u v ψ R hB.1 hB.2.1]
    rfl
  have hRead : ψ ∘ moved =ᶠ[𝓝 z] ξ R := by
    filter_upwards [hNear] with w hw
    exact ψ.toPartialEquiv.right_inv (hBuffer w (hSub hw)).2.2
  have hSrc : moved z ∈ ψ.source := ψ.toPartialEquiv.map_target hT
  let e : E ≃L[ℝ] E := chordFlowTangentTransport A hω.isNondegenerate (moved z) z.2
  let B : E ≃L[ℝ] E := partialChartFrame ψ (moved z) hSrc
  have hDeriv (w : Point) : B (mfderiv Space I moved z w) = fderiv ℝ (ξ R) z w := by
    have hcomp := mfderiv_comp z (ψ.mdifferentiableAt (by simp) hSrc) hd
    have heq : mfderiv Space 𝓘(ℝ,E) (ψ ∘ moved) z = fderiv ℝ (ξ R) z := by
      rw [mfderiv_eq_fderiv]
      exact hRead.fderiv_eq
    have h := DFunLike.congr_fun (heq.symm.trans hcomp) w
    erw [← partialChartFrame_toContinuousLinearMap ψ (moved z) hSrc] at h
    exact h.symm
  let a : E := mfderiv Space I moved z (1,0)
  let b : E := mfderiv Space I moved z (0,1)
  let residual : E := stripResidual A m z
  have hReal : e.symm residual = a + chordFlowPulledStructure A hω.isNondegenerate (moved z) z.2 b :=
    chordFlow_movingFrame_stripResidual A hω.isNondegenerate m moved hd hEq
  have hPull : chordFlowPulledStructure A hω.isNondegenerate (moved z) z.2 b =
      J.toEndomorphism (moved z) b := hJ b
  have hReal' := hReal.trans (congrArg (fun c : E ↦ a + c) hPull)
  have hB : B (J.toEndomorphism (moved z) b) =
      J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (moved z)) (B b) :=
    partialChartFrame_structure J ψ hSrc b
  have hAt : ψ (moved z) = ξ R z := hRead.eq_of_nhds
  change B (e.symm residual) = _
  refine (congrArg (fun c : E ↦ B c) hReal').trans ?_
  rw [map_add,hB,hAt,show B a = _ from hDeriv (1,0),show B b = _ from hDeriv (0,1)]

end JainFirst.Floer.V4
