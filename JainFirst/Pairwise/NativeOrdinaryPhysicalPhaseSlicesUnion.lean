module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesGraph

/-! One physical inverse on the union of the exact admitted radial balls.
A retained family may expose only a common lower bound for its tube radii.
The union construction therefore covers every original region without
silently shrinking it to that lower bound or reselecting its tube. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The increasing radial union retains every individually certified
coordinate ball, even if the public frame record stores only a lower bound. -/
def admittedRadiusUnion (r : A → ℝ) : Set E := {v | ∃ a : A, v ∈ ball 0 (r a)}

theorem isOpen_admittedRadiusUnion (r : A → ℝ) : IsOpen (admittedRadiusUnion (E := E) r) := by
  have he : admittedRadiusUnion (E := E) r = ⋃ a, ball 0 (r a) := by ext v; simp [admittedRadiusUnion]
  rw [he]
  exact isOpen_iUnion fun _ ↦ isOpen_ball

local notation "IE" => 𝓘(ℝ, E)
local notation "I₀" => ModelWithCorners.prod IP IE
local notation "I₁" => ModelWithCorners.prod IP I

/-- Compatible literal tubes have one augmented physical inverse on the
union of their full radii. The input fibre derivative is the true one. -/
theorem exists_augmentedRadiusUnionChart
    (U : Set Point) (hU : IsOpen U) (r : A → ℝ) (F : Point × E → M)
    (hsmooth : ∀ a : A, ContMDiffOn I₀ I ∞ F (U ×ˢ ball (0 : E) (r a)))
    (hinjective : ∀ a : A, ∀ w ∈ U,
      InjOn (fun v : E ↦ F (w,v)) (ball (0 : E) (r a)))
    (hvertical : ∀ a : A, ∀ w ∈ U, ∀ v ∈ ball (0 : E) (r a),
      Injective (mfderiv IE I (fun y : E ↦ F (w,y)) v)) :
    ∃ C : PartialDiffeomorph I₀ I₁ (Point × E) (Point × M) ∞,
      C.source = U ×ˢ admittedRadiusUnion (E := E) r ∧
      (C : Point × E → Point × M) = fun p ↦ (p.1, F p) := by
  let Ω := U ×ˢ admittedRadiusUnion (E := E) r
  let G : Point × E → Point × M := fun p ↦ (p.1,F p)
  have hopen : IsOpen Ω := hU.prod (isOpen_admittedRadiusUnion r)
  have hFsmooth : ContMDiffOn I₀ I ∞ F Ω := by
    intro x hx
    obtain ⟨a,ha⟩ := hx.2
    exact ((hsmooth a x ⟨hx.1,ha⟩).contMDiffAt
      ((hU.prod isOpen_ball).mem_nhds ⟨hx.1,ha⟩)).contMDiffWithinAt
  have hG : ContMDiffOn I₀ I₁ ∞ G Ω := contMDiff_fst.contMDiffOn.prodMk hFsmooth
  have hinj : InjOn G Ω := by
    intro x hx y hy he
    change (x.1,F x) = (y.1,F y) at he
    have hw : x.1 = y.1 := (Prod.mk.inj he).1
    have hf : F (x.1,x.2) = F (y.1,y.2) := (Prod.mk.inj he).2
    obtain ⟨a,ha⟩ := hx.2
    obtain ⟨b,hb⟩ := hy.2
    rw [← hw] at hf
    have hxy : x.2 = y.2 := by
      rcases le_total (r a) (r b) with hab | hba
      · exact hinjective b x.1 hx.1 (ball_subset_ball hab ha) hb hf
      · exact hinjective a x.1 hx.1 ha (ball_subset_ball hba hb) hf
    exact Prod.ext hw hxy
  have hlocal : IsLocalDiffeomorphOn I₀ I₁ ∞ G Ω := by
    intro x
    have hD : MDifferentiableAt I₀ I F x.val :=
      ((hFsmooth x.val x.property).contMDiffAt (hopen.mem_nhds x.property)).mdifferentiableAt (by simp)
    have hder : Injective (mfderiv I₀ I₁ G x.val) := by
      intro v w he
      change mfderiv I₀ I₁ (fun p : Point × E ↦ (p.1,F p)) x.val v =
        mfderiv I₀ I₁ (fun p : Point × E ↦ (p.1,F p)) x.val w at he
      erw [mfderiv_prodMk mdifferentiableAt_fst hD,mfderiv_fst] at he
      change (v.1,mfderiv I₀ I F x.val v) = (w.1,mfderiv I₀ I F x.val w) at he
      have hfirst : v.1 = w.1 := (Prod.mk.inj he).1
      have hsecond : mfderiv I₀ I F x.val v = mfderiv I₀ I F x.val w := (Prod.mk.inj he).2
      let j : E → Point × E := fun ξ ↦ (x.val.1,ξ)
      have hj₀ : j x.val.2 = x.val := Prod.eta _
      have hj : MDifferentiableAt IE I₀ j x.val.2 :=
        mdifferentiableAt_const.prodMk mdifferentiableAt_id
      have hjet (d : E) :
          mfderiv IE I (fun y : E ↦ F (x.val.1,y)) x.val.2 d =
            mfderiv I₀ I F x.val (0,d) := by
        have hc : mfderiv IE I (F ∘ j) x.val.2 =
            (mfderiv I₀ I F x.val).comp (mfderiv IE I₀ j x.val.2) :=
          mfderiv_comp_of_eq (f := j) hD hj hj₀
        have hd : mfderiv IE I₀ j x.val.2 d = (0,d) := by
          change mfderiv IE I₀ (fun ξ : E ↦ (x.val.1,ξ)) x.val.2 d = _
          rw [mfderiv_prod_right]
          rfl
        exact (DFunLike.congr_fun hc d).trans (congrArg (fun z ↦ mfderiv I₀ I F x.val z) hd)
      have hzero : mfderiv I₀ I F x.val ((0 : Point),v.2-w.2) = 0 := by
        have hsub : v-w = ((0 : Point),v.2-w.2) := Prod.ext (sub_eq_zero.mpr hfirst) rfl
        rw [← hsub,map_sub,hsecond,sub_self]
      obtain ⟨a,ha⟩ := x.property.2
      have hvw : v.2-w.2 = 0 := by
        apply hvertical a x.val.1 x.property.1 x.val.2 ha
        rw [hjet,hzero,map_zero]
      exact Prod.ext hfirst (sub_eq_zero.mp hvw)
    exact isLocalDiffeomorphAt_of_injective_mfderiv hG hopen x.property
      BoundarylessManifold.isInteriorPoint (by simp) hder rfl
  exact ⟨hlocal.partialDiffeomorphOfInjOn hopen hinj,
    hlocal.partialDiffeomorphOfInjOn_source hopen hinj,
    hlocal.coe_partialDiffeomorphOfInjOn hopen hinj⟩

/-- The abstract union theorem applied to exact whole-fibre translations
of the original retained tubes. Neither tube radius nor allowed state
region is changed. -/
theorem exists_augmentedRadiusUnionChart_of_tubes
    {δ : ℝ} (planes : A → Bool → ℝ → Submodule ℝ E)
    (S : ∀ a : A, SpatialStripTube I (M := M) δ (planes a))
    (Θ : A → E ≃ₗᵢ[ℝ] E) (shift : A → ℝ)
    (U : Set Point) (hU : IsOpen U) (hUi : U ⊆ Floer.openStrip)
    (F : Point × E → M)
    (hcoincide : ∀ a : A, ∀ w ∈ U, ∀ v : E,
      F (w,v) = (S a).tube (w-(shift a,0),Θ a v)) :
    ∃ C : PartialDiffeomorph I₀ I₁ (Point × E) (Point × M) ∞,
      C.source = U ×ˢ admittedRadiusUnion (E := E) (fun a ↦ (S a).radius) ∧
      (C : Point × E → Point × M) = fun p ↦ (p.1,F p) := by
  have hclosed (a : A) {w : Point} (hw : w ∈ U) :
      w-(shift a,0) ∈ Floer.closedStrip := by
    change (w-(shift a,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact Ioo_subset_Icc_self (hUi hw)
  have hball (a : A) {v : E} (hv : v ∈ ball 0 (S a).radius) :
      Θ a v ∈ ball 0 (S a).radius := by
    simpa only [mem_ball,dist_zero_right,(Θ a).norm_map] using hv
  apply exists_augmentedRadiusUnionChart U hU (fun a ↦ (S a).radius) F
  · intro a
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    have hj : ContDiff ℝ ∞ (fun p : Point × E ↦ (p.1-(shift a,0),Θ a p.2)) :=
      (contDiff_fst.sub contDiff_const).prodMk ((Θ a).toContinuousLinearEquiv.contDiff.comp contDiff_snd)
    have hmap : MapsTo (fun p : Point × E ↦ (p.1-(shift a,0),Θ a p.2))
        (U ×ˢ ball (0 : E) (S a).radius) (Floer.closedStrip ×ˢ ball (0 : E) (S a).radius) :=
      fun p hp ↦ ⟨hclosed a hp.1,hball a hp.2⟩
    have h := (S a).tube_smooth.comp hj.contMDiff.contMDiffOn hmap
    exact h.congr (fun p hp ↦ hcoincide a p.1 hp.1 p.2)
  · intro a w hw v hv y hy he
    apply (Θ a).injective
    apply (S a).tube_injective (w-(shift a,0)) (hball a hv) (hball a hy)
    exact (hcoincide a w hw v).symm.trans (he.trans (hcoincide a w hw y))
  · intro a w hw v hv
    let j : E → Point × E := fun y ↦ (w-(shift a,0),y)
    have hsub : MapsTo j (ball (0 : E) (S a).radius)
        (Floer.closedStrip ×ˢ ball (0 : E) (S a).radius) :=
      fun y hy ↦ ⟨hclosed a hw,hy⟩
    have htube : ContMDiffOn IE I ∞ (fun y : E ↦ (S a).tube (w-(shift a,0),y))
        (ball (0 : E) (S a).radius) :=
      (S a).tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn hsub
    have hdiff : MDifferentiableAt IE I (fun y : E ↦ (S a).tube (w-(shift a,0),y))
        (Θ a v) :=
      ((htube (Θ a v) (hball a hv)).contMDiffAt
        (isOpen_ball.mem_nhds (hball a hv))).mdifferentiableAt (by simp)
    have heq : (fun y : E ↦ F (w,y)) =
        (fun y : E ↦ (S a).tube (w-(shift a,0),y)) ∘ (Θ a) :=
      funext (hcoincide a w hw)
    have hΘs : ContMDiff IE IE ∞ (Θ a) :=
      (Θ a).toContinuousLinearEquiv.contDiff.contMDiff
    have hΘ : MDifferentiableAt IE IE (Θ a) v := hΘs.mdifferentiableAt (by simp)
    have hdΘ : mfderiv IE IE (Θ a) v = (Θ a).toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact (Θ a).toContinuousLinearMap.fderiv
    let Q := ((S a).tube_frame (w-(shift a,0)) (Θ a v) (hball a hv)).symm
    have hread (x : E) : (mfderiv IE I (fun y : E ↦ F (w,y)) v x : E) = Q (Θ a x) := by
      rw [heq,mfderiv_comp v hdiff hΘ,hdΘ]
      change (mfderiv IE I (fun y : E ↦ (S a).tube (w-(shift a,0),y))
        (Θ a v) (Θ a x) : E) = Q (Θ a x)
      exact ((S a).tube_frame_symm (w-(shift a,0)) (Θ a v)
        (hball a hv) (Θ a x)).symm
    intro x y he
    apply (Θ a).injective
    apply Q.injective
    exact (hread x).symm.trans (he.trans (hread y))

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_augmentedRadiusUnionChart_of_tubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_augmentedRadiusUnionChart_of_tubes
