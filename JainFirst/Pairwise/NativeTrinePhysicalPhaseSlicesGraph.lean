module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesAmbient
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

/-! The inverse of the actual augmented tube on its entire interior
coordinate ball. This uses the derivative and fibre injectivity already
required of the original tube, not a smaller near-zero inverse. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)

local notation "IE" => 𝓘(ℝ, E)
local notation "I₀" => ModelWithCorners.prod IP IE
local notation "I₁" => ModelWithCorners.prod IP I

/-- Keeping the point as first coordinate gives one true graph chart. -/
def augmentedTube (x : Point × E) : Point × M := (x.1, S.tube x)

/-- Every point of the original open strip times the full displacement
ball is in the domain of one augmented partial diffeomorphism. -/
theorem exists_augmentedTubeChart :
    ∃ C : PartialDiffeomorph I₀ I₁ (Point × E) (Point × M) ∞,
      C.source = openStrip ×ˢ ball (0 : E) S.radius ∧
      (C : Point × E → Point × M) = augmentedTube S := by
  let Ω := openStrip ×ˢ ball (0 : E) S.radius
  let F := augmentedTube S
  have hOpen : IsOpen Ω :=
    (isOpen_Ioo.preimage continuous_snd).prod isOpen_ball
  have hTube : ContMDiffOn I₀ I ∞ S.tube Ω := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    apply S.tube_smooth.mono (t := Ω)
    intro x hx
    change x ∈ openStrip ×ˢ ball (0 : E) S.radius at hx
    exact ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  have hF : ContMDiffOn I₀ I₁ ∞ F Ω := contMDiff_fst.contMDiffOn.prodMk hTube
  have hinj : InjOn F Ω := by
    intro x hx y hy he
    change (x.1, S.tube x) = (y.1, S.tube y) at he
    have hxy : x.1 = y.1 := congrArg (Prod.fst : Point × M → Point) he
    have hv : S.tube (x.1, x.2) = S.tube (y.1, y.2) :=
      congrArg (Prod.snd : Point × M → M) he
    rw [← hxy] at hv
    exact Prod.ext hxy (S.tube_injective x.1 hx.2 hy.2 hv)
  have hLocal : IsLocalDiffeomorphOn I₀ I₁ ∞ F Ω := by
    intro x
    have hT := (hTube x.val x.property).contMDiffAt (hOpen.mem_nhds x.property)
    have hD : MDifferentiableAt I₀ I S.tube x.val := hT.mdifferentiableAt (by simp)
    have hDeriv : Injective (mfderiv I₀ I₁ F x.val) := by
      intro v w h
      change mfderiv I₀ I₁ (fun x : Point × E ↦ (x.1, S.tube x)) x.val v =
        mfderiv I₀ I₁ (fun x : Point × E ↦ (x.1, S.tube x)) x.val w at h
      erw [mfderiv_prodMk mdifferentiableAt_fst hD, mfderiv_fst] at h
      change (v.1, mfderiv I₀ I S.tube x.val v) =
        (w.1, mfderiv I₀ I S.tube x.val w) at h
      have hComponents := Prod.mk.inj h
      have hFirst : v.1 = w.1 := hComponents.1
      have hSecond : mfderiv I₀ I S.tube x.val v = mfderiv I₀ I S.tube x.val w :=
        hComponents.2
      let j : E → Point × E := fun ξ ↦ (x.val.1, ξ)
      have hj₀ : j x.val.2 = x.val := Prod.eta _
      have hj : MDifferentiableAt IE I₀ j x.val.2 :=
        mdifferentiableAt_const.prodMk mdifferentiableAt_id
      have hjDeriv (d : E) : mfderiv IE I₀ j x.val.2 d = (0,d) := by
        change mfderiv IE I₀ (fun ξ : E ↦ (x.val.1, ξ)) x.val.2 d = (0,d)
        rw [mfderiv_prod_right]
        rfl
      have hVertical (d : E) :
          (S.tube_frame x.val.1 x.val.2 x.property.2).symm d =
            mfderiv I₀ I S.tube x.val (0,d) := by
        rw [S.tube_frame_symm]
        change mfderiv IE I (S.tube ∘ j) x.val.2 d = _
        let d' : TangentSpace IE x.val.2 := d
        have hComp : mfderiv IE I (S.tube ∘ j) x.val.2 =
            (mfderiv I₀ I S.tube x.val).comp (mfderiv IE I₀ j x.val.2) :=
          mfderiv_comp_of_eq (f := j) hD hj hj₀
        have hD' : mfderiv IE I₀ j x.val.2 d' = (0, d) := hjDeriv d
        exact (DFunLike.congr_fun hComp d').trans
          (congrArg (fun q : Point × E ↦ mfderiv I₀ I S.tube x.val q) hD')
      have hZero : mfderiv I₀ I S.tube x.val ((0 : Point), v.2 - w.2) = 0 := by
        have hSub : v - w = ((0 : Point), v.2 - w.2) :=
          Prod.ext (sub_eq_zero.mpr hFirst) rfl
        rw [← hSub, map_sub, hSecond, sub_self]
      have hVW : v.2 - w.2 = 0 := by
        apply (S.tube_frame x.val.1 x.val.2 x.property.2).symm.injective
        rw [hVertical, hZero, map_zero]
      exact Prod.ext hFirst (sub_eq_zero.mp hVW)
    exact isLocalDiffeomorphAt_of_injective_mfderiv hF hOpen x.property
      BoundarylessManifold.isInteriorPoint (by simp) hDeriv rfl
  exact ⟨hLocal.partialDiffeomorphOfInjOn hOpen hinj,
    hLocal.partialDiffeomorphOfInjOn_source hOpen hinj,
    hLocal.coe_partialDiffeomorphOfInjOn hOpen hinj⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
