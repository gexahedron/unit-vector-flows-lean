module

public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Floer.V4.PairExistence.StationaryStripFrameBounds
import all JainFirst.Pairwise.TrineArcFrameBounds
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTangents
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Ends

/-! Moving-frame tubes for the actual trine and equator inclusions. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm
local notation "planes" Q₀:max Q₁:max => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) Q₁ Q₀)


/-- The actual Hamiltonian-flow frame is uniformly equivalent to the native
model norm over every closed coordinate ball contained in the adapted chart. -/
theorem exists_trineChordFlowChartTube_frameNormBounds
    (P : StripData trineProductForm) (hform : trineProductForm.IsNondegenerate)
    (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    {r : ℝ} (hball : closedBall (0 : TrineArcFibre) r ⊆ ψ.target) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (q : TrineArcFibre) (hq : q ∈ closedBall (0 : TrineArcFibre) r),
      ∀ v : TangentSpace I₃ (chordFlowChartTube P ψ (t, q)),
      ‖chordFlowChartTubeFrame P hform ψ t q (hball hq) v‖ ≤
        C * ‖tangentSpaceCastModel I₃ (chordFlowChartTube P ψ (t, q)) v‖ ∧
      ‖tangentSpaceCastModel I₃ (chordFlowChartTube P ψ (t, q)) v‖ ≤
        C * ‖chordFlowChartTubeFrame P hform ψ t q (hball hq) v‖ := by
  let tube := chordFlowChartTube P ψ
  let f : ℝ × TrineArcFibre → (Vec3 × (Vec3 × Vec3)) := trineInclusion ∘ tube
  let U : Set (ℝ × TrineArcFibre) := (univ : Set ℝ) ×ˢ ψ.target
  have hU : IsOpen U := isOpen_univ.prod ψ.open_target
  have hT := chordFlowChartTube_smooth P hform ψ
  have hf : ContDiffOn ℝ ∞ f U :=
    (trineInclusion_contMDiff.comp_contMDiffOn hT).contDiffOn
  let A (q : ℝ × TrineArcFibre) : TrineArcFibre →L[ℝ] (Vec3 × (Vec3 × Vec3)) :=
    (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ ℝ TrineArcFibre)
  have hAc : ContinuousOn A U :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hnorm (t : ℝ) (x : TrineArcFibre) (hxO : x ∈ ψ.target) (a : TrineArcFibre) :
      ‖A (t, x) a‖ = ‖tangentSpaceCastModel I₃ (tube (t, x))
        ((chordFlowChartTubeFrame P hform ψ t x hxO).symm a)‖ := by
    have hf' : DifferentiableAt ℝ f (t, x) :=
      (hf.contDiffAt (hU.mem_nhds (show (t, x) ∈ U from ⟨mem_univ _, hxO⟩))).differentiableAt (by simp)
    have hg : HasFDerivAt (fun v : TrineArcFibre ↦ (t, v)) (ContinuousLinearMap.inr ℝ ℝ TrineArcFibre) x := by
      have hpair : HasFDerivAt (fun v : TrineArcFibre ↦ (t, v))
          ((0 : TrineArcFibre →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ TrineArcFibre)) x :=
        (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
      have hEq : ((0 : TrineArcFibre →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ TrineArcFibre)) =
          ContinuousLinearMap.inr ℝ ℝ TrineArcFibre := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [hEq] at hpair
      exact hpair
    let g : TrineArcFibre → TrineProduct := fun v ↦ tube (t, v)
    have hgi : MDifferentiableAt 𝓘(ℝ, TrineArcFibre) I₃ g x := by
      have hgs : ContMDiffOn 𝓘(ℝ, TrineArcFibre) I₃ ∞ g ψ.target :=
        hT.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
          (fun _ hv ↦ ⟨mem_univ _, hv⟩)
      exact ((hgs x hxO).contMDiffAt (ψ.open_target.mem_nhds hxO)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp x
      ((trineInclusion_contMDiff (g x)).mdifferentiableAt (by simp)) hgi
    rw [mfderiv_eq_fderiv] at hcomp
    have hDer : A (t, x) a =
        mvfderiv I₃ (trineInclusion) (g x)
          (mfderiv 𝓘(ℝ, TrineArcFibre) I₃ g x a) :=
      (DFunLike.congr_fun (hf'.hasFDerivAt.comp x hg).fderiv a).symm.trans
        (DFunLike.congr_fun hcomp a)
    rw [hDer, ← chordFlowChartTubeFrame_symm P hform ψ t x hxO, norm_mvfderiv_trineInclusion]
  let K : Set (ℝ × TrineArcFibre) := Icc (0 : ℝ) 1 ×ˢ closedBall 0 r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hinj : ∀ q ∈ K, Injective (A q) := by
    rintro ⟨t, x⟩ hq
    have hx := hball hq.2
    apply (injective_iff_map_eq_zero (A (t, x)).toLinearMap).2
    intro v hv
    have h := hnorm t x hx v
    change ‖A (t, x) v‖ = _ at h
    change A (t, x) v = 0 at hv
    rw [hv, norm_zero] at h
    apply (chordFlowChartTubeFrame P hform ψ t x hx).symm.injective
    apply (tangentSpaceCastModel I₃ (tube (t, x))).injective
    simp only [map_zero]
    exact norm_eq_zero.mp h.symm
  have hKU : K ⊆ U := fun _ hq ↦ ⟨mem_univ _, hball hq.2⟩
  obtain ⟨C, hC, hb⟩ := exists_norm_bounds_of_compact_injective_family hK A (hAc.mono hKU) hinj
  refine ⟨C, hC, ?_⟩
  intro t ht q hq v
  let e := chordFlowChartTubeFrame P hform ψ t q (hball hq)
  have h := hb (t, q) ⟨ht, hq⟩ (e v)
  have hn := hnorm t q (hball hq) (e v)
  change ‖A (t, q) (e v)‖ = ‖tangentSpaceCastModel I₃ (tube (t, q)) (e.symm (e v))‖ at hn
  rw [e.symm_apply_apply] at hn
  rw [hn] at h
  exact ⟨h.2, h.1⟩


variable (D : StripData trineProductForm)
local notation "C" => HamiltonianChord D globalTrine globalEquators

private theorem stationary_trine_compactMap
    {g o : C} (u : Floer.Strip D g o) (hu : ¬u.Nonstationary)
    (s t : ChordInterval) : u.map (s, t) = g.val t := by
  have hEq : (fun s : ChordInterval ↦ u.map (s, t)) = fun _ ↦ g.val t := by
    apply Native.Slice.Block.denseRange_stripParameter.equalizer
      (u.map.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    funext a
    have h := u.stripMap_eq_chord_of_not_nonstationary hu false (a, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem _ t.property
    change u.map (stripParameter a, chordParameter (t : ℝ)) =
      g.val (chordParameter (t : ℝ)) at h
    simpa only [ht, Function.comp_apply, id_eq] using h
  exact congrFun hEq s

/-- A genuine growing-strip tube for a centered simultaneous height chart. -/
theorem exists_trineChordFlow_stationaryTube (g : C)
    (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
    (hx : g.val chordStart ∈ ψ.source) (h0 : ψ (g.val chordStart) = 0)
    {Q₀ Q₁ : Submodule ℝ TrineArcFibre}
    (hL₀ : ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀)
    (hL₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ T : StripValueTube I₃ (M := TrineProduct) δ (planes Q₀ Q₁),
      ∃ hball : closedBall (0 : TrineArcFibre) T.radius ⊆ ψ.target,
      T.tube = chordFlowChartTube D ψ ∧
      (∀ τ : ℝ, ∀ (q : TrineArcFibre) (hq : q ∈ ball (0 : TrineArcFibre) T.radius),
        (T.tube_frame τ q hq : TrineArcFibre ≃L[ℝ] TrineArcFibre) =
          chordFlowChartTubeFrame D (hω).isNondegenerate ψ τ q
            (hball (ball_subset_closedBall hq))) ∧
      (∀ b ∈ T.region, ∀ s v,
        (T.frame b (s, 0) v ∈ Q₀ ↔ (B false).TangentAt (stripMap (T.map b) (s, 0)) v) ∧
        (T.frame b (s, 1) v ∈ Q₁ ↔ (B true).TangentAt (stripMap (T.map b) (s, 1)) v)) ∧
      (∀ o : C, ∀ u : Floer.Strip D g o, ¬u.Nonstationary → T.map 0 = u.map) ∧
      ∃ bound : ℝ, 0 < bound ∧ ∀ b ∈ T.region, ∀ w ∈ Floer.closedStrip, ∀ v,
        ‖T.frame b w v‖ ≤ bound * ‖tangentSpaceCastModel I₃ (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I₃ (stripMap (T.map b) w) v‖ ≤ bound * ‖T.frame b w v‖ := by
  obtain ⟨r, hr, hball⟩ := exists_chartTubeRadius ψ hx h0
  obtain ⟨R, hR, hBoundary⟩ :=
    exists_growingStrip_vanishingRepresentative δ hδ (planes Q₀ Q₁)
  let hOpen : ball (0 : TrineArcFibre) r ⊆ ψ.target := ball_subset_closedBall.trans hball
  let T := stripValueTubeOfChordFlowChart D (hω).isNondegenerate ψ hr hOpen R hR
  refine ⟨T, hball, rfl, (fun _ _ _ ↦ rfl), ?_, ?_, ?_⟩
  · intro b hb s v
    let _ : (B false).model.Boundaryless := trineArcBrane_boundaryless false
    let _ : (B true).model.Boundaryless := trineArcBrane_boundaryless true
    have hAt (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip) :
        stripMap (T.map b) w = chordFlowChartTube D ψ (w.2, T.value b ⟨w, hw⟩) :=
      T.stripMap_eq_tube hb hw
    have hAtFrame (w : ℝ × ℝ) (hw : w ∈ Floer.closedStrip) :
        (T.frame b w : TrineArcFibre ≃L[ℝ] TrineArcFibre) =
          chordFlowChartTubeFrame D (hω).isNondegenerate ψ w.2
            (T.value b ⟨w, hw⟩) (hOpen (T.value_ball hb ⟨w, hw⟩)) :=
      T.frame_eq_tubeFrame hb hw
    have h₀ : (s, (0 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have h₁ : (s, (1 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    have hL₀' : ψ.toOpenPartialHomeomorph.IsImage (B false).support Q₀ := by
      rw [trineArcBrane_support]
      exact hL₀
    have hL₁' : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' (B true).support)
        Q₁ := by
      rw [trineArcBrane_support]
      exact hL₁
    constructor
    · have hq : T.value b ⟨(s, 0), h₀⟩ ∈ Q₀ := hBoundary b false s
      have h := chordFlowChartTubeFrame_lower_mem_tangentAt D hω (B false) ψ Q₀
        (trineArcBrane_isSmoothEmbedding false) hL₀' (hOpen (T.value_ball hb ⟨(s, 0), h₀⟩)) hq
        (show TrineArcFibre from v)
      exact (congrArg (fun e : TrineArcFibre ≃L[ℝ] TrineArcFibre ↦ e v ∈ Q₀) (hAtFrame (s, 0) h₀)).to_iff.trans
        (h.trans (congrArg (fun z : TrineProduct ↦ (B false).TangentAt z (show TrineArcFibre from v))
          (hAt (s, 0) h₀).symm).to_iff)
    · have hq : T.value b ⟨(s, 1), h₁⟩ ∈ Q₁ := hBoundary b true s
      have h := chordFlowChartTubeFrame_upper_mem_tangentAt D hω (B true) ψ Q₁
        (trineArcBrane_lagrangian true) hL₁' (hOpen (T.value_ball hb ⟨(s, 1), h₁⟩)) hq (show TrineArcFibre from v)
      exact (congrArg (fun e : TrineArcFibre ≃L[ℝ] TrineArcFibre ↦ e v ∈ Q₁) (hAtFrame (s, 1) h₁)).to_iff.trans
        (h.trans (congrArg (fun z : TrineProduct ↦ (B true).TangentAt z (show TrineArcFibre from v))
          (hAt (s, 1) h₁).symm).to_iff)
  · intro o u hu
    apply ContinuousMap.ext
    rintro ⟨s, t⟩
    rw [T.map_zero_eq_tube, stationary_trine_compactMap D u hu]
    have hx₀ : ψ.symm 0 = g.val chordStart := by
      rw [← h0]
      exact ψ.toPartialEquiv.left_inv hx
    change chordFlow D 0 (t : ℝ) (ψ.symm 0) = g.val t
    rw [hx₀]
    exact chord_eq_flow D (hω).isNondegenerate g t
  · obtain ⟨bound, hC, hnorm⟩ := exists_trineChordFlowChartTube_frameNormBounds
      D (hω).isNondegenerate ψ hball
    refine ⟨bound, hC, fun b hb w hw v ↦ ?_⟩
    let q := T.value b ⟨w, hw⟩
    have hq := T.value_ball hb ⟨w, hw⟩
    have hFr := T.frame_eq_tubeFrame hb hw
    have hnorm' := hnorm w.2 hw q (ball_subset_closedBall hq) (show TrineArcFibre from v)
    change ‖T.frame b w v‖ ≤ bound * ‖(show TrineArcFibre from v)‖ ∧
      ‖(show TrineArcFibre from v)‖ ≤ bound * ‖T.frame b w v‖
    exact ((congrArg (fun e : TrineArcFibre ≃L[ℝ] TrineArcFibre ↦ ‖e v‖ ≤ bound * ‖(show TrineArcFibre from v)‖ ∧
      ‖(show TrineArcFibre from v)‖ ≤ bound * ‖e v‖) hFr).to_iff).2 hnorm'

end JainFirst.Pairwise.TrineAmbient
