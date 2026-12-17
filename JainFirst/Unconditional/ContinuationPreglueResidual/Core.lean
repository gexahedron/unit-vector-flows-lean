module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-!
# Physical residual in the original chord-flow chart

The longitudinal splice coordinate is read through the actual Hamiltonian
flow of its endpoint datum. The time derivative of that flow cancels the
Hamiltonian term, before taking any norm. A fixed compact coordinate ball
therefore bounds the ambient residual by the first derivative of the same
coordinate field. Neither a residual estimate nor a replacement Floer datum
is an input.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}

/-- The literal original inverse chart followed by the original flow,
read in the supplied ambient embedding. -/
def ambientChordTube (i : M → A) (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (p : ℝ × V) : A := i (C.flow p.1 (C.chart.symm p.2))

theorem contDiffOn_ambientChordTube (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (C : ChordFlowCoordinates P L₀ L₁ γ V) :
    ContDiffOn ℝ ∞ (ambientChordTube i C) (univ ×ˢ C.chart.target) := by
  have hψ : ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞
      (fun p : ℝ × V ↦ C.chart.symm p.2) (univ ×ˢ C.chart.target) :=
    C.chart.symm.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn
      (fun _ hp ↦ hp.2)
  exact (i.contMDiff.comp_contMDiffOn
    (C.flow_smooth.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk hψ))).contDiffOn

/-- At an actual physical point the Hamiltonian time derivative cancels.
The two remaining terms contain only the derivative of the coordinate
field, in the same original flow/chart. -/
theorem ambient_residual_eq_chart_derivatives
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (J : (ℝ × A) → A →L[ℝ] A)
    (hJ : ∀ t (x : M) (v : TangentSpace I x),
      J (t, i x) (mfderiv I 𝓘(ℝ, A) i x v) =
        mfderiv I 𝓘(ℝ, A) i x (P.complexStructure.tangentEndomorphism (t, x) v))
    {K : ContinuationData form} (m : C(Square, M)) (ξ : Point → V)
    {z : Point} (hz : z ∈ openStrip) (hξ : DifferentiableAt ℝ ξ z)
    (hTarget : ξ z ∈ C.chart.target)
    (hmap : stripMap m =ᶠ[𝓝 z] fun q ↦ C.flow q.2 (C.chart.symm (ξ q)))
    (hExact : K.ExactOnStripData P {z.1}) :
    mfderiv I 𝓘(ℝ, A) i (stripMap m z) (continuationNativeResidual K m z) =
      fderiv ℝ (ambientChordTube i C) (z.2, ξ z) (0, fderiv ℝ ξ z (1, 0)) +
        J (z.2, i (stripMap m z))
          (fderiv ℝ (ambientChordTube i C) (z.2, ξ z) (0, fderiv ℝ ξ z (0, 1))) := by
  let g := ambientChordTube i C
  let q : Point → M := fun p ↦ C.flow p.2 (C.chart.symm (ξ p))
  let x := C.chart.symm (ξ z)
  let y := C.flow z.2 x
  let D := fderiv ℝ g (z.2, ξ z)
  let L : E →L[ℝ] A := mfderiv I 𝓘(ℝ, A) i (stripMap m z)
  let T : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap m) z
  let X : E := form.hamiltonianVectorField (fun a ↦ P.hamiltonian (z.2, a)) (stripMap m z)
  let J₀ : E →L[ℝ] E := P.complexStructure.tangentEndomorphism (z.2, stripMap m z)
  have hvalue : stripMap m z = y := hmap.eq_of_nhds
  have hψ := (C.chart.symm.mdifferentiableAt (by simp) hTarget).comp z hξ.mdifferentiableAt
  have hsnd : MDifferentiableAt 𝓘(ℝ, Point) 𝓘(ℝ) (Prod.snd : Point → ℝ) z :=
    (hasFDerivAt_snd (p := z)).differentiableAt.mdifferentiableAt
  have hq : MDifferentiableAt 𝓘(ℝ, Point) I q z :=
    (C.flow_smooth.mdifferentiableAt (by simp)).comp z (hsnd.prodMk hψ)
  have hm : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap m) z :=
    hq.congr_of_eventuallyEq hmap
  have hg : DifferentiableAt ℝ g (z.2, ξ z) :=
    ((contDiffOn_ambientChordTube i C).contDiffAt
      ((isOpen_univ.prod C.chart.open_target).mem_nhds ⟨mem_univ _, hTarget⟩)).differentiableAt
        (by simp)
  have harg : HasFDerivAt (fun p : Point ↦ (p.2, ξ p))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ ξ z)) z :=
    hasFDerivAt_snd.prodMk hξ.hasFDerivAt
  have hcomp := hg.hasFDerivAt.comp z harg
  have hemb : (fun p : Point ↦ g (p.2, ξ p)) =ᶠ[𝓝 z] i ∘ stripMap m := by
    filter_upwards [hmap] with p hp
    exact congrArg i hp.symm
  have hread (v : Point) : L (T v) = D (v.2, fderiv ℝ ξ z v) := by
    have hc := mfderiv_comp z (i.contMDiff.mdifferentiableAt (by simp)) hm
    have he : mfderiv 𝓘(ℝ, Point) 𝓘(ℝ, A) (i ∘ stripMap m) z =
        D.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ ξ z)) := by
      rw [mfderiv_eq_fderiv, ← hemb.fderiv_eq]
      exact hcomp.fderiv
    have hh := DFunLike.congr_fun (hc.symm.trans he) v
    exact hh
  have htime : D (1, 0) = L X := by
    have hline : HasFDerivAt (fun t : ℝ ↦ (t, ξ z))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] V)) z.2 :=
      (hasFDerivAt_id z.2).prodMk (hasFDerivAt_const _ _)
    have htcomp := hg.hasFDerivAt.comp z.2 hline
    have hflow : MDifferentiableAt 𝓘(ℝ) I (fun t ↦ C.flow t x) z.2 :=
      (C.flow_smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have hi := mfderiv_comp z.2 (i.contMDiff.mdifferentiableAt (by simp)) hflow
    have hTimeRead : mfderiv 𝓘(ℝ) 𝓘(ℝ, A) (i ∘ fun t ↦ C.flow t x) z.2 =
        D.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] V)) :=
      htcomp.hasMFDerivAt.mfderiv
    have htime0 : D (1, 0) = mfderiv I 𝓘(ℝ, A) i y
        (mfderiv 𝓘(ℝ) I (fun t ↦ C.flow t x) z.2 1) :=
      DFunLike.congr_fun (hTimeRead.symm.trans hi) (1 : ℝ)
    have hODE : (show E from mfderiv 𝓘(ℝ) I (fun t ↦ C.flow t x) z.2 1) =
        (show E from form.hamiltonianVectorField (fun a ↦ P.hamiltonian (z.2, a)) y) :=
      C.hamiltonian_flow.2.2 z.2 (Ioo_subset_Icc_self hz) x
    have htime1 := htime0.trans (congrArg
      (fun v : E ↦ (show A from mfderiv I 𝓘(ℝ, A) i y v)) hODE)
    exact htime1.trans (congrArg
      (fun a : M ↦ (show A from mfderiv I 𝓘(ℝ, A) i a
        (form.hamiltonianVectorField (fun b ↦ P.hamiltonian (z.2, b)) a)))
      hvalue).symm
  have hds := hread (1, 0)
  have hdt := hread (0, 1)
  have hdt' :
      L (T (0, 1) - X) =
          D (0, fderiv ℝ ξ z (0, 1)) := by
    rw [map_sub, hdt, ← htime]
    have hh : ((1 : ℝ), fderiv ℝ ξ z (0, 1)) =
        (1, 0) + (0, fderiv ℝ ξ z (0, 1)) := by ext <;> simp
    rw [hh, map_add]
    abel
  have hJ₀ (v : E) : J (z.2, i (stripMap m z)) (L v) = L (J₀ v) :=
    hJ z.2 (stripMap m z) v
  rw [continuationNativeResidual_eq_of_exact hExact m (mem_singleton _), map_add]
  change L (T (1, 0)) + L (J₀ (T (0, 1) - X)) = _
  rw [hds, ← hJ₀, hdt']

/-- Fixed finite-dimensional flow and structure coefficients on a compact
coordinate ball give an actual, uniform physical residual estimate.
The radius and comparison constant precede every map and every neck. -/
theorem exists_ambient_residual_chart_bound
    [FiniteDimensional ℝ E] [I.Boundaryless]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (C : ChordFlowCoordinates P L₀ L₁ γ V) :
    ∃ r > (0 : ℝ), closedBall (0 : V) r ⊆ C.chart.target ∧
      ∃ B ≥ (0 : ℝ), ∀ (K : ContinuationData form) (m : C(Square, M)) (ξ : Point → V)
        (z : Point), z ∈ openStrip → DifferentiableAt ℝ ξ z → ‖ξ z‖ ≤ r →
        (stripMap m =ᶠ[𝓝 z] fun q ↦ C.flow q.2 (C.chart.symm (ξ q))) →
        K.ExactOnStripData P {z.1} →
        ‖(show A from mfderiv I 𝓘(ℝ, A) i (stripMap m z) (continuationNativeResidual K m z))‖ ≤
          B * ‖fderiv ℝ ξ z‖ := by
  let _ : Nonempty M := ⟨γ chordStart⟩
  obtain ⟨O, hO, hiO, _, n, hn, hni⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let J := spatialAmbientStructure i n P.complexStructure
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O) :=
    contDiffOn_spatialAmbientStructure i n P.complexStructure hO i.contMDiff hn
  have hJactual : ∀ t (x : M) (v : TangentSpace I x),
      J (t, i x) (mfderiv I 𝓘(ℝ, A) i x v) =
        mfderiv I 𝓘(ℝ, A) i x (P.complexStructure.tangentEndomorphism (t, x) v) :=
    spatialAmbientStructure_apply_inclusion i n P.complexStructure hO i.contMDiff hn
      (fun x _ ↦ hiO (mem_range_self x)) hni
  have hzero : (0 : V) ∈ C.chart.target := C.center_zero ▸ C.chart.map_source C.center_mem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp C.chart.open_target 0 hzero
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : closedBall (0 : V) r ⊆ C.chart.target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  let U : Set (ℝ × V) := univ ×ˢ C.chart.target
  let Q : Set (ℝ × V) := Width ×ˢ closedBall (0 : V) r
  let g := ambientChordTube i C
  have hU : IsOpen U := isOpen_univ.prod C.chart.open_target
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQU : Q ⊆ U := fun p hp ↦ ⟨mem_univ _, hclosed hp.2⟩
  have hg : ContDiffOn ℝ ∞ g U := contDiffOn_ambientChordTube i C
  have hD : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU (by simp)
  have hG : ContinuousOn (fun p : ℝ × V ↦ J (p.1, g p)) U :=
    hJ.continuousOn.comp (continuousOn_fst.prodMk hg.continuousOn)
      (fun p _ ↦ ⟨mem_univ _, hiO (mem_range_self _)⟩)
  obtain ⟨B₀, hB₀⟩ := hQ.exists_bound_of_continuousOn (hD.mono hQU)
  obtain ⟨B₁, hB₁⟩ := hQ.exists_bound_of_continuousOn (hG.mono hQU)
  let D₀ := max B₀ 0
  let J₀ := max B₁ 0
  have hD₀ : 0 ≤ D₀ := le_max_right _ _
  have hJ₀ : 0 ≤ J₀ := le_max_right _ _
  refine ⟨r, hr, hclosed, (1 + J₀) * D₀, mul_nonneg (by positivity) hD₀, ?_⟩
  intro K m ξ z hz hξ hξr hmap hExact
  have hq : (z.2, ξ z) ∈ Q := ⟨Ioo_subset_Icc_self hz, mem_closedBall_zero_iff.mpr hξr⟩
  have hd : ‖fderiv ℝ g (z.2, ξ z)‖ ≤ D₀ :=
    (hB₀ _ hq).trans (le_max_left _ _)
  have hj : ‖J (z.2, i (stripMap m z))‖ ≤ J₀ := by
    have he : i (stripMap m z) = g (z.2, ξ z) := congrArg i hmap.eq_of_nhds
    rw [he]
    exact (hB₁ _ hq).trans (le_max_left _ _)
  rw [ambient_residual_eq_chart_derivatives i C J hJactual m ξ hz hξ
    (hclosed (mem_closedBall_zero_iff.mpr hξr)) hmap hExact]
  have hdir (v : Point) (hv : ‖v‖ ≤ 1) :
      ‖fderiv ℝ g (z.2, ξ z) (0, fderiv ℝ ξ z v)‖ ≤ D₀ * ‖fderiv ℝ ξ z‖ := by
    have hb : ‖fderiv ℝ ξ z v‖ ≤ ‖fderiv ℝ ξ z‖ :=
      ((fderiv ℝ ξ z).le_opNorm v).trans
        ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_one _))
    refine ((fderiv ℝ g (z.2, ξ z)).le_opNorm _).trans ?_
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact mul_le_mul hd hb (norm_nonneg _) hD₀
  have hds := hdir (1, 0) (by simp [Prod.norm_def])
  have hdt := hdir (0, 1) (by simp [Prod.norm_def])
  have hJdt : ‖J (z.2, i (stripMap m z))
      (fderiv ℝ g (z.2, ξ z) (0, fderiv ℝ ξ z (0, 1)))‖ ≤
        J₀ * (D₀ * ‖fderiv ℝ ξ z‖) :=
    ((J _).le_opNorm _).trans (mul_le_mul hj hdt (norm_nonneg _) hJ₀)
  exact ((norm_add_le _ _).trans (add_le_add hds hJdt)).trans_eq (by ring)

end JainFirst.Unconditional.ContinuationPreglueResidual
