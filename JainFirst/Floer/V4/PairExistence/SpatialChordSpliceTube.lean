module

public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompactification
public import JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-! The geometric splice supplies an actual spatial chart on the native
completed strip source. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 140000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ : ℝ)

local notation "F" => chordFlowSplicedTube A hσ ψ S T eL eR ℓ
local notation "N" => chordSplicedCoordinate A hσ ψ S T eL eR ℓ
local notation "K" => chordFlowSplicedCompactTube A hσ ψ S T eL eR ℓ
local notation "Middle" => ({z : Point | z.1 ∈ Ioo (-2 : ℝ) 2} ∩ closedStrip)

private theorem clamp_chordTime_eq_of_mem {z : Point} (hz : z ∈ closedStrip) :
    (chordParameter z.2 : ℝ) = z.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hz)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] in
private theorem MDifferentiableAt_spatial_fibre
    (S : SpatialStripTube I (M := M) δ P) {z : Point} (hz : z ∈ closedStrip)
    {x : E} (hx : x ∈ ball 0 S.radius) :
    MDifferentiableAt 𝓘(ℝ,E) I (fun y ↦ S.tube (z,y)) x := by
  have h := S.tube_smooth.comp (f := fun y : E ↦ (z,y))
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (s := ball 0 S.radius)
    (fun _ hy ↦ ⟨hz,hy⟩)
  exact ((h x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)

/-- A locally checked central splice and its exact outer plateau
identities give a genuine native chart with the stated physical tube. -/
theorem exists_spatialStripTube_chordSplice (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 < r)
    (hLeft : MapsTo eL (ball 0 r) (ball 0 S.radius))
    (hRight : MapsTo eR (ball 0 r) (ball 0 T.radius))
    (hN : ContDiffOn ℝ ∞ (fun p : Point × E ↦ N p.1 p.2) (Middle ×ˢ ball 0 r))
    (hMid : ∀ z ∈ Middle, ∀ x ∈ ball (0 : E) r,
      N z x ∈ ψ.target ∧
      F (z,x) = chordFlowChartTube A ψ (z.2,N z x) ∧
      (fderiv ℝ (N z) x).IsInvertible)
    (hMidInj : ∀ z ∈ Middle, InjOn (N z) (ball 0 r)) :
    ∃ U : SpatialStripTube I (M := M) δ (chordSplicedPlanes A hσ ψ S T eL eR B ℓ),
      U.radius = r ∧ U.compactTube = K ∧ EqOn U.tube F (closedStrip ×ˢ univ) := by
  let D : Set (Point × E) := closedStrip ×ˢ ball 0 r
  let L (p : Point × E) := S.tube (p.1+(ℓ,0),eL p.2)
  let R (p : Point × E) := T.tube (p.1-(ℓ,0),eR p.2)
  let C (p : Point × E) := chordFlowChartTube A ψ (p.1.2,N p.1 p.2)
  have hsL {z : Point} (hz : z ∈ closedStrip) : z+(ℓ,0) ∈ closedStrip := by
    change (z+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz
  have hsR {z : Point} (hz : z ∈ closedStrip) : z-(ℓ,0) ∈ closedStrip := by
    change (z-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact hz
  have hL : ContMDiffOn 𝓘(ℝ,Point × E) I ∞ L D :=
    S.tube_smooth.comp (((contDiff_fst.add contDiff_const).prodMk
      (eL.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn)
        (fun _ h ↦ ⟨hsL h.1,hLeft h.2⟩)
  have hR : ContMDiffOn 𝓘(ℝ,Point × E) I ∞ R D :=
    T.tube_smooth.comp (((contDiff_fst.sub contDiff_const).prodMk
      (eR.contDiff.comp contDiff_snd)).contMDiff.contMDiffOn)
        (fun _ h ↦ ⟨hsR h.1,hRight h.2⟩)
  have hC : ContMDiffOn 𝓘(ℝ,Point × E) I ∞ C (Middle ×ˢ ball 0 r) :=
    (chordFlowChartTube_smooth A hσ ψ).comp
      ((((contDiff_snd.comp contDiff_fst).contDiffOn).prodMk hN).contMDiffOn)
      (fun _ h ↦ ⟨mem_univ _,(hMid _ h.1 _ h.2).1⟩)
  have hLong : Continuous (fun p : Point × E ↦ p.1.1) := continuous_fst.comp continuous_fst
  have hF : ContMDiffOn 𝓘(ℝ,Point × E) I ∞ F D := by
    intro p hp
    by_cases h₀ : p.1.1 < -1
    · apply (hL p hp).congr_of_eventuallyEq_of_mem _ hp
      have hNear := hLong.continuousAt.eventually (eventually_lt_nhds h₀)
      filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with q hq
      exact chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ q.2 (show q.1.1 < -1 from hq).le
    · by_cases h₁ : 1 < p.1.1
      · apply (hR p hp).congr_of_eventuallyEq_of_mem _ hp
        have hNear := hLong.continuousAt.eventually (eventually_gt_nhds h₁)
        filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with q hq
        exact chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ q.2 (show 1 < q.1.1 from hq).le
      · let N₀ : Set (Point × E) := {q | q.1.1 ∈ Ioo (-2 : ℝ) 2}
        have hOpen : IsOpen N₀ := isOpen_Ioo.preimage hLong
        have hIn : p ∈ N₀ := by
          change p.1.1 ∈ Ioo (-2 : ℝ) 2
          exact ⟨by linarith [le_of_not_gt h₀],by linarith [le_of_not_gt h₁]⟩
        apply (contMDiffWithinAt_inter (hOpen.mem_nhds hIn)).1
        have he : D ∩ N₀ = Middle ×ˢ ball (0 : E) r := by
          ext q
          change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _
          tauto
        rw [he]
        exact (hC.congr (fun q hq ↦ (hMid _ hq.1 _ hq.2).2.1)) p (he ▸ ⟨hp,hIn⟩)
  let P' := chordSplicedPlanes A hσ ψ S T eL eR B ℓ
  let F' (p : Point × E) := F ((p.1.1,(chordParameter p.1.2 : ℝ)),p.2)
  have hEq : EqOn F' F (closedStrip ×ˢ (univ : Set E)) := by
    intro p hp
    change F ((p.1.1,(chordParameter p.1.2 : ℝ)),p.2) = F p
    have hz := clamp_chordTime_eq_of_mem hp.1
    rw [hz]
  have hInj (z : Point) : InjOn (fun x : E ↦ F' (z,x)) (ball 0 r) := by
    let w : Point := (z.1,(chordParameter z.2 : ℝ))
    have hw : w ∈ closedStrip := (chordParameter z.2).property
    intro x hx y hy he
    change F (w,x) = F (w,y) at he
    by_cases h₀ : w.1 ≤ -1
    · rw [chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ _ h₀,
        chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ _ h₀] at he
      exact eL.injective (S.tube_injective _ (hLeft hx) (hLeft hy) he)
    · by_cases h₁ : 1 ≤ w.1
      · rw [chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ _ h₁,
          chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ _ h₁] at he
        exact eR.injective (T.tube_injective _ (hRight hx) (hRight hy) he)
      · have hz : w ∈ Middle := ⟨⟨by linarith [lt_of_not_ge h₀],by linarith [lt_of_not_ge h₁]⟩,hw⟩
        rw [(hMid _ hz _ hx).2.1,(hMid _ hz _ hy).2.1] at he
        exact hMidInj _ hz hx hy
          (chordFlowChartTube_injective A hσ ψ w.2 (hMid _ hz _ hx).1 (hMid _ hz _ hy).1 he)
  have hFrames (z : Point) (x : E) (hx : x ∈ ball 0 r) :
      ∃ e : E ≃L[ℝ] TangentSpace I (F' (z,x)), ∀ u,
        e u = mfderiv 𝓘(ℝ,E) I (fun y ↦ F' (z,y)) x u := by
    let w : Point := (z.1,(chordParameter z.2 : ℝ))
    have hw : w ∈ closedStrip := (chordParameter z.2).property
    by_cases h₀ : w.1 ≤ -1
    · have he : (fun y ↦ F' (z,y)) = fun y ↦ S.tube (w+(ℓ,0),eL y) :=
        funext fun y ↦ chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ y h₀
      let J : E ≃L[ℝ] E := S.tube_frame (w+(ℓ,0)) (eL x) (hLeft hx)
      refine ⟨eL.trans J.symm,fun u ↦ ?_⟩
      have hD : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) eL x :=
        eL.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
      have hComp : (fun y : E ↦ S.tube (w+(ℓ,0),eL y)) =
          (fun y : E ↦ S.tube (w+(ℓ,0),y)) ∘ eL := rfl
      calc
        (eL.trans J.symm) u = mfderiv 𝓘(ℝ,E) I (fun y ↦ S.tube (w+(ℓ,0),y)) (eL x) (eL u) :=
          S.tube_frame_symm (w+(ℓ,0)) (eL x) (hLeft hx) (eL u)
        _ = mfderiv 𝓘(ℝ,E) I (fun y ↦ F' (z,y)) x u := by
          have hd := mfderiv_comp_apply x (MDifferentiableAt_spatial_fibre S (hsL hw) (hLeft hx)) hD u
          have hDerivative : fderiv ℝ (⇑eL : E → E) x = eL.toContinuousLinearMap :=
            eL.toContinuousLinearMap.hasFDerivAt.fderiv
          rw [mfderiv_eq_fderiv,hDerivative] at hd
          rw [he,hComp]
          exact hd.symm
    · by_cases h₁ : 1 ≤ w.1
      · have he : (fun y ↦ F' (z,y)) = fun y ↦ T.tube (w-(ℓ,0),eR y) :=
          funext fun y ↦ chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ y h₁
        let J : E ≃L[ℝ] E := T.tube_frame (w-(ℓ,0)) (eR x) (hRight hx)
        refine ⟨eR.trans J.symm,fun u ↦ ?_⟩
        have hD : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) eR x :=
          eR.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
        have hComp : (fun y : E ↦ T.tube (w-(ℓ,0),eR y)) =
            (fun y : E ↦ T.tube (w-(ℓ,0),y)) ∘ eR := rfl
        calc
          (eR.trans J.symm) u = mfderiv 𝓘(ℝ,E) I (fun y ↦ T.tube (w-(ℓ,0),y)) (eR x) (eR u) :=
            T.tube_frame_symm (w-(ℓ,0)) (eR x) (hRight hx) (eR u)
          _ = mfderiv 𝓘(ℝ,E) I (fun y ↦ F' (z,y)) x u := by
            have hd := mfderiv_comp_apply x (MDifferentiableAt_spatial_fibre T (hsR hw) (hRight hx)) hD u
            have hDerivative : fderiv ℝ (⇑eR : E → E) x = eR.toContinuousLinearMap :=
              eR.toContinuousLinearMap.hasFDerivAt.fderiv
            rw [mfderiv_eq_fderiv,hDerivative] at hd
            rw [he,hComp]
            exact hd.symm
      · have hz : w ∈ Middle := ⟨⟨by linarith [lt_of_not_ge h₀],by linarith [lt_of_not_ge h₁]⟩,hw⟩
        let u := N w x
        have hu := (hMid _ hz _ hx).1
        obtain ⟨e,he⟩ := (hMid _ hz _ hx).2.2
        let J : E ≃L[ℝ] E := chordFlowChartTubeFrame A hσ ψ w.2 u hu
        change ∃ e' : E ≃L[ℝ] E, ∀ y, e' y = mfderiv 𝓘(ℝ,E) I (fun q ↦ F' (z,q)) x y
        refine ⟨e.trans J.symm,fun y ↦ ?_⟩
        have hN' : ContDiffOn ℝ ∞ (N w) (ball 0 r) :=
          hN.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hv ↦ ⟨hz,hv⟩)
        have hD : DifferentiableAt ℝ (N w) x :=
          ((hN' x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
        have hQ : MDifferentiableAt 𝓘(ℝ,E) I (fun q ↦ chordFlowChartTube A ψ (w.2,q)) u := by
          have hQ₀ : ContMDiffOn 𝓘(ℝ,E) I ∞ (fun q ↦ chordFlowChartTube A ψ (w.2,q)) ψ.target :=
            (chordFlowChartTube_smooth A hσ ψ).comp
            ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn)
            (fun v hv ↦ ⟨mem_univ _,hv⟩)
          exact ((hQ₀ u hu).contMDiffAt (ψ.open_target.mem_nhds hu)).mdifferentiableAt (by simp)
        have hEqV : (fun q ↦ F' (z,q)) =ᶠ[𝓝 x]
            fun q ↦ chordFlowChartTube A ψ (w.2,N w q) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun v hv ↦ (hMid _ hz _ hv).2.1
        have hEqD : (mfderiv 𝓘(ℝ,E) I (fun q ↦ F' (z,q)) x y : E) =
            mfderiv 𝓘(ℝ,E) I ((fun q ↦ chordFlowChartTube A ψ (w.2,q)) ∘ N w) x y :=
          DFunLike.congr_fun (hEqV.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)) y
        calc
          (e.trans J.symm) y = mfderiv 𝓘(ℝ,E) I (fun q ↦ chordFlowChartTube A ψ (w.2,q)) u (e y) :=
            chordFlowChartTubeFrame_symm A hσ ψ w.2 u hu (e y)
          _ = mfderiv 𝓘(ℝ,E) I ((fun q ↦ chordFlowChartTube A ψ (w.2,q)) ∘ N w) x y := by
            rw [mfderiv_comp_apply x hQ hD.mdifferentiableAt,mfderiv_eq_fderiv,← he]
            rfl
          _ = _ := hEqD.symm
  choose e he using hFrames
  obtain ⟨value,hValue,_⟩ := exists_growingStrip_vanishingRepresentative δ hδ P'
  let V : SpatialStripTube I (M := M) δ P' :=
    { value := value
      value_smooth := hValue
      radius := r
      radius_pos := hr
      tube := F'
      compactTube := K
      compactTube_continuous := continuousOn_chordFlowSplicedCompactTube A hσ ψ S T eL eR ℓ hLeft hRight hF
      compactTube_pullback := chordFlowSplicedCompactTube_pullback A hσ ψ S T eL eR ℓ
      tube_smooth := hF.congr (fun p hp ↦ hEq ⟨hp.1,mem_univ _⟩)
      tube_injective := hInj
      tube_frame := fun z x hx ↦ (e z x hx).symm
      tube_frame_symm := fun z x hx y ↦ he z x hx y }
  exact ⟨V,rfl,rfl,hEq⟩

end JainFirst.Floer.V4
