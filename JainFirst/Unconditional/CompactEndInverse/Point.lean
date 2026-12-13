module
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Analysis.SpatialChartTranslationKernel
public import TauCeti.Geometry.Manifold.ContMDiff.LeftInverse
import all JainFirst.Floer.StripCore
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartHamiltonianDifferential

/-! Physical translation in the local chart including the Hamiltonian field of the chosen end. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open JainFirst.Unconditional.RelativeIdentityRegularity

open Floer
open Floer.V4 (spatialAmbientStructure contDiffOn_spatialAmbientStructure
  spatialAmbientStructure_apply_inclusion)
open JainFirst.Analysis
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

theorem compact_local_translation
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (u : Strip A input output) (X : ℝ × W → W)
    (hX : ∀ t x, X (t,i x) = mfderiv I 𝓘(ℝ,W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x))
    (hXs : ∀ t x, ContDiffAt ℝ 1 X (t,i x))
    (F : CobordismFixedBoundaryAmbientFrame i u.map) {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ planes)
    (hMap : S.map 0 = u.map)
    (hFrame : ∀ w a (h0 : (0 : E) ∈ ball 0 S.radius),
      ((S.tube_frame w 0 h0).symm a : E) = (F.frame (stripParameter w.1, chordParameter w.2) a : E))
    {z : Point} (hz : z ∈ openStrip) :
    let Φ : Point × E → W := i ∘ S.tube
    let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
    ∃ (U : Set W) (r : W → M), IsOpen U ∧ range i ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, W) I ∞ r U ∧ LeftInverse r i ∧
      ∃ (R : Point × E → W →L[ℝ] E),
        ContDiffAt ℝ ∞ R (z, 0) ∧
        (∀ᶠ p in 𝓝 (z, (0 : E)), LeftInverse (R p) (chartFibreFDeriv Φ p.1 p.2)) ∧
        let J := spatialAmbientStructure i r A.complexStructure
        fderiv ℝ ξ z ds + R (z, 0) (J (z.2, Φ (z, 0))
          (chartFibreFDeriv Φ z 0 (fderiv ℝ ξ z dt))) +
        fderiv ℝ (fun q ↦ R (z, q) (spatialChartPerturbedCRResidual Φ
          (fun y w ↦ J (y.2, w)) (fun y w ↦ X (y.2,w)) ds dt z q)) 0 (ξ z) = 0 := by
  let Φ : Point × E → W := i ∘ S.tube
  let ξ := cobordismFixedBoundary_longitudinalField u.map F.frame
  let _ : Nonempty M := ⟨u.map (chordStart, chordStart)⟩
  obtain ⟨U, hU, hRange, _, r, hr, hri⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let J := spatialAmbientStructure i r A.complexStructure
  have hLeft : LeftInverse r i := hri
  have hi := i.contMDiff
  have h0 : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  have hclosed (w : Point) (hw : w ∈ openStrip) : closedStrip ∈ 𝓝 w :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  have hc : (fun w : Point ↦ S.tube (w, 0)) = stripMap u.map := by
    funext w
    calc
      _ = S.compactTube ((stripParameter w.1, chordParameter w.2), 0) :=
        (S.compactTube_pullback w 0).symm
      _ = S.map 0 (stripParameter w.1, chordParameter w.2) := (S.map_zero _).symm
      _ = _ := congrArg (fun m : C(Square, M) ↦ m (stripParameter w.1, chordParameter w.2)) hMap
  have hcenter (w : Point) : Φ (w, 0) = i (stripMap u.map w) :=
    congrArg i (congrFun hc w)
  have hΦOn : ContDiffOn ℝ ∞ Φ (closedStrip ×ˢ ball 0 S.radius) :=
    (hi.comp_contMDiffOn S.tube_smooth).contDiffOn
  have hΦ (w : Point) (hw : w ∈ openStrip) : ContDiffAt ℝ ∞ Φ (w, 0) :=
    (hΦOn _ ⟨Ioo_subset_Icc_self hw, h0⟩).contDiffAt (prod_mem_nhds (hclosed w hw) (isOpen_ball.mem_nhds h0))
  have hB (w : Point) (hw : w ∈ openStrip) (v : Point) :
      chartBaseFDeriv Φ w 0 v =
        mfderiv I 𝓘(ℝ, W) i (stripMap u.map w) (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w v) := by
    have hu := ((u.smooth w (Ioo_subset_Icc_self hw)).contMDiffAt (hclosed w hw)).mdifferentiableAt (by simp)
    have h := mfderiv_comp_apply w (hi.mdifferentiableAt (by simp)) hu v
    rw [mfderiv_eq_fderiv] at h
    have hp : (fun y : Point ↦ Φ (y, 0)) = i ∘ stripMap u.map := funext hcenter
    change fderiv ℝ (fun y : Point ↦ Φ (y, 0)) w v = _
    rw [hp]
    exact h
  have hV (w : Point) (hw : w ∈ openStrip) (v : E) :
      chartFibreFDeriv Φ w 0 v =
        mfderiv I 𝓘(ℝ, W) i (stripMap u.map w) ((F.frame (stripParameter w.1, chordParameter w.2)) v) := by
    let Tg : E → M := fun a ↦ S.tube (w, a)
    have hT : ContMDiffOn 𝓘(ℝ, E) I ∞ Tg (ball 0 S.radius) :=
      S.tube_smooth.comp ((contDiff_const (c := w)).prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun a ha ↦ ⟨Ioo_subset_Icc_self hw, ha⟩)
    have hTd := ((hT 0 h0).contMDiffAt (isOpen_ball.mem_nhds h0)).mdifferentiableAt (by simp)
    have ht := mfderiv_comp_apply (0 : E) (hi.mdifferentiableAt (by simp)) hTd v
    rw [mfderiv_eq_fderiv] at ht
    let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
    change chartFibreFDeriv Φ w 0 v = D (stripMap u.map w) (F.frame _ v)
    calc
      _ = D (S.tube (w, 0)) (mfderiv 𝓘(ℝ, E) I Tg 0 v) := ht
      _ = D (S.tube (w, 0)) ((S.tube_frame w 0 h0).symm v) :=
        congrArg (D (S.tube (w, 0))) (S.tube_frame_symm w 0 h0 v).symm
      _ = D (S.tube (w, 0)) (F.frame (stripParameter w.1, chordParameter w.2) v) :=
        congrArg (D (S.tube (w, 0))) (hFrame w v h0)
      _ = _ := congrArg (fun x : M ↦ D x (F.frame (stripParameter w.1, chordParameter w.2) v))
        (congrFun hc w)
  let G (p : Point × E) := chartFibreFDeriv Φ p.1 p.2
  have hGinj : Injective (G (z, 0)) := by
    intro a b hab
    apply (F.frame (stripParameter z.1, chordParameter z.2)).injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (stripMap u.map z)
    change chartFibreFDeriv Φ z 0 a = chartFibreFDeriv Φ z 0 b at hab
    rwa [hV z hz, hV z hz] at hab
  have hG0 : (G (z, 0)).HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hGinj
  have hGsmall : G =ᶠ[𝓝 (z, (0 : E))] (fun p ↦
      (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ Point E)) := by
    have hnear : openStrip ×ˢ ball (0 : E) S.radius ∈ 𝓝 (z, (0 : E)) :=
      prod_mem_nhds ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz) (isOpen_ball.mem_nhds h0)
    filter_upwards [hnear] with p hp
    have hh := (hΦOn p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩).contDiffAt
      (prod_mem_nhds (hclosed p.1 hp.1) (isOpen_ball.mem_nhds hp.2))
    exact chartFibreFDeriv_eq_comp_inr (hh.differentiableAt (by simp))
  have hG : ContDiffAt ℝ ∞ G (z, 0) :=
    (((hΦ z hz).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const).congr_of_eventuallyEq hGsmall
  obtain ⟨R, hR, hRLeft⟩ := hG.contMDiffAt.exists_contMDiffAt_leftInverse hG0
  have hRS : ContDiffAt ℝ ∞ R (z, 0) := hR.contDiffAt
  have hInv : LeftInverse (R (z, 0)) (chartFibreFDeriv Φ z 0) := hRLeft.self_of_nhds
  have hJ0 : DifferentiableAt ℝ J (z.2, Φ (z, 0)) := by
    have hm : (z.2, Φ (z, 0)) ∈ (univ : Set ℝ) ×ˢ U :=
      ⟨mem_univ _, by rw [hcenter]; exact hRange (mem_range_self (stripMap u.map z))⟩
    exact ((contDiffOn_spatialAmbientStructure i r A.complexStructure hU hi hr _ hm).contDiffAt
      ((isOpen_univ.prod hU).mem_nhds hm)).differentiableAt (by simp)
  have hR0 : DifferentiableAt ℝ (fun q : E ↦ R (z, q)) 0 :=
    (hRS.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hξ : DifferentiableAt ℝ ξ z :=
    (((contDiffOn_cobordismFixedBoundary_longitudinalField i u.map F u.smooth) z
      (Ioo_subset_Icc_self hz)).contDiffAt (hclosed z hz)).differentiableAt (by simp)
  have hVel : ∀ᶠ w in 𝓝 z, chartFibreFDeriv Φ w 0 (ξ w) = chartBaseFDeriv Φ w 0 ds := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
    rw [hV w hw, hB w hw ds]
    change mfderiv I 𝓘(ℝ, W) i (stripMap u.map w)
      (F.frame (stripParameter w.1, chordParameter w.2) (cobordismFixedBoundary_longitudinalField u.map F.frame w)) = _
    rw [cobordismFixedBoundary_longitudinalField_eq_open u.map F.frame hw,
      ContinuousLinearEquiv.apply_symm_apply]
  have hSol : ∀ᶠ w in 𝓝 z, spatialChartPerturbedCRResidual Φ
      (fun y v ↦ J (y.2, v)) (fun y w ↦ X (y.2,w)) ds dt w 0 = 0 := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz] with w hw
    have hEq := u.equation w hw
    rw [stripTimeDerivative] at hEq
    change chartBaseFDeriv Φ w 0 ds + J (w.2, Φ (w, 0))
      (chartBaseFDeriv Φ w 0 dt - X (w.2, Φ (w,0))) = 0
    rw [hB w hw ds,hB w hw dt,hcenter w,hX]
    let D : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i (stripMap u.map w)
    let a : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w ds
    let d : E := mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w dt
    let f : E := form.hamiltonianVectorField (fun y ↦ A.hamiltonian (w.2,y)) (stripMap u.map w)
    change D a + J (w.2, i (stripMap u.map w)) (D d - D f) = 0
    rw [← map_sub]
    have hJ := spatialAmbientStructure_apply_inclusion i r A.complexStructure hU hi hr
      (fun x _ ↦ hRange (mem_range_self x)) hLeft w.2 (stripMap u.map w)
      (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w dt -
        form.hamiltonianVectorField (fun y ↦ A.hamiltonian (w.2,y)) (stripMap u.map w))
    have hJ' : J (w.2, i (stripMap u.map w)) (D (d-f)) =
        D (A.complexStructure.tangentEndomorphism (w.2, stripMap u.map w) (d-f)) := hJ
    rw [hJ']
    let b : E := A.complexStructure.tangentEndomorphism (w.2, stripMap u.map w)
      (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) w dt -
        form.hamiltonianVectorField (fun y ↦ A.hamiltonian (w.2,y)) (stripMap u.map w))
    have he : a + b = 0 := hEq
    change D a + D b = 0
    rw [← map_add, he, map_zero]
  have hX0 : DifferentiableAt ℝ X (z.2, Φ (z,0)) := by
    rw [hcenter]
    exact (hXs _ _).differentiableAt one_ne_zero
  refine ⟨U, r, hU, hRange, hr, hLeft, R, hRS, hRLeft, ?_⟩
  exact spatialChartPerturbedCR_translation_eq_zero ((hΦ z hz).of_le (by simp)) hJ0
    hX0 hR0 hξ hInv hVel hSol

end JainFirst.Pairwise
