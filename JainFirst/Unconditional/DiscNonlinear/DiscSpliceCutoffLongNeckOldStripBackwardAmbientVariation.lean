module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import Mathlib.Analysis.Calculus.MeanValue

/-! The inverse frame of the supplied original spatial strip tube,
composed with its actual backward Hamiltonian flow and the ambient
inclusion, has bounded first variation on a fixed closed rectangle.
No new physical frame, operator, or radius uniform in the node is used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {D : Type} [Fintype D]

variable (A : StripData (sphereProductForm D)) {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
  (T : SpatialStripTube (sphereProductModel D) (M := (D → UnitSphere)) δ planes)

local notation "Box" => (fun node : ℝ ↦ Icc (node-1) (node+1) ×ˢ Icc (0 : ℝ) 1)

/-- Exact ambient derivative of the actual old spatial inverse frame
after flowing from the physical p.2 backwards to t₀. -/
def oldStripBackwardAmbient (t₀ : ℝ) (p : Point) : (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → Vec3) :=
  let y := stripMap (T.map 0) p
  let g := chordFlow A p.2 t₀
  ((mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) (sphereProductInclusion D)) (g y)).comp ((mfderiv (sphereProductModel D) (sphereProductModel D) g y).comp
    ((T.frame 0 p).symm).toContinuousLinearMap)

/-- A finite same-tube operator-norm variation bound on one fixed
rectangle covering the original attaching node. The argument keeps
the whole closed transverse interval, including both genuine edges. -/
theorem exists_oldStripBackwardAmbient_lipschitz
    (node t₀ : ℝ) :
    ContDiffOn ℝ ∞ (oldStripBackwardAmbient A T t₀) (Box node) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Box node, ∀ q ∈ Box node,
      ‖oldStripBackwardAmbient A T t₀ p - oldStripBackwardAmbient A T t₀ q‖ ≤
        C * ‖p - q‖ := by
  let K := Box node
  let Ω : Set (Point × (D → EuclideanSpace ℝ (Fin 2))) := K ×ˢ ball (0 : (D → EuclideanSpace ℝ (Fin 2))) T.radius
  let τ (z : Point × (D → EuclideanSpace ℝ (Fin 2))) : (D → Vec3) :=
    (sphereProductInclusion D) (chordFlow A z.1.2 t₀ (T.tube z))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hCv : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
  have hKU : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Icc (show node-1 < node+1 by linarith)).prod
      (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num))
  have hΩ : UniqueDiffOn ℝ Ω := hKU.prod isOpen_ball.uniqueDiffOn
  have hT : ContMDiffOn 𝓘(ℝ, Point × (D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D) ∞ T.tube Ω :=
    T.tube_smooth.mono (fun _ hz ↦ ⟨hz.1.2,hz.2⟩)
  have ht : ContMDiff 𝓘(ℝ, Point × (D → EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ) ∞
      (fun z : Point × (D → EuclideanSpace ℝ (Fin 2)) ↦ z.1.2) :=
    (contDiff_snd.comp contDiff_fst).contMDiff
  have hTime : ContMDiffOn 𝓘(ℝ, Point × (D → EuclideanSpace ℝ (Fin 2)))
      (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : Point × (D → EuclideanSpace ℝ (Fin 2)) ↦ (z.1.2,t₀)) Ω :=
    (ht.prodMk (contMDiff_const (c := t₀))).contMDiffOn
  have hFlow : ContMDiffOn 𝓘(ℝ, Point × (D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D) ∞
      (fun z : Point × (D → EuclideanSpace ℝ (Fin 2)) ↦ chordFlow A z.1.2 t₀ (T.tube z)) Ω :=
    (chordFlow_contMDiff A (sphereProductForm_isSymplectic D).isNondegenerate).comp_contMDiffOn
      (hTime.prodMk hT)
  have hτ : ContDiffOn ℝ ∞ τ Ω := by
    have hh := ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hFlow).contDiffOn
    exact hh.congr fun _ _ ↦ rfl
  let j := ContinuousLinearMap.inr ℝ Point (D → EuclideanSpace ℝ (Fin 2))
  let B (p : Point) : (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → Vec3) := (fderivWithin ℝ τ Ω (p,0)).comp j
  have hSmB : ContDiffOn ℝ ∞ B K :=
    ((hτ.fderivWithin (m := ∞) hΩ (by simp)).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨hp,mem_ball_self T.radius_pos⟩)).clm_comp contDiffOn_const
  have hEq : EqOn B (oldStripBackwardAmbient A T t₀) K := by
    intro p hp
    have hp' : p ∈ Floer.closedStrip := hp.2
    have h0 : (0 : (D → EuclideanSpace ℝ (Fin 2))) ∈ ball 0 T.radius := mem_ball_self T.radius_pos
    have hp0 : (p,(0 : (D → EuclideanSpace ℝ (Fin 2)))) ∈ Ω := ⟨hp,h0⟩
    have he : ∀ᶠ u in 𝓝 (0 : (D → EuclideanSpace ℝ (Fin 2))), (p,u) ∈ Ω :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) (fun _ hu ↦ ⟨hp,hu⟩)
    have hWithin : HasFDerivWithinAt τ (fderivWithin ℝ τ Ω (p,0)) Ω (p,0) :=
      ((hτ (p,0) hp0).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hF : HasFDerivAt (fun u : (D → EuclideanSpace ℝ (Fin 2)) ↦ τ (p,u)) (B p) 0 :=
      hWithin.comp_hasFDerivAt (0 : (D → EuclideanSpace ℝ (Fin 2))) (hasFDerivAt_prodMk_right p (0 : (D → EuclideanSpace ℝ (Fin 2)))) he
    let y := T.tube (p,0)
    let g := chordFlow A p.2 t₀
    let U : (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) := mfderiv 𝓘(ℝ,(D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D) (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ T.tube (p,a)) 0
    let L : (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → Vec3) := (mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) (sphereProductInclusion D)) (g y)
    let G : (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) := mfderiv (sphereProductModel D) (sphereProductModel D) g y
    have hTubeOn : ContMDiffOn 𝓘(ℝ,(D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D) ∞ (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ T.tube (p,a)) (ball 0 T.radius) :=
      T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn.contMDiffOn
        (fun _ ha ↦ ⟨hp',ha⟩)
    have hOld : HasMFDerivAt 𝓘(ℝ,(D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D) (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ T.tube (p,a)) 0 U :=
      ((hTubeOn.contMDiffAt (isOpen_ball.mem_nhds h0)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hPair : ContMDiff (sphereProductModel D) ((𝓘(ℝ).prod 𝓘(ℝ)).prod (sphereProductModel D)) ∞
        (fun x : (D → UnitSphere) ↦ ((p.2,t₀),x)) :=
      contMDiff_const.prodMk contMDiff_id
    have hG : HasMFDerivAt (sphereProductModel D) (sphereProductModel D) g y G :=
      (((chordFlow_contMDiff A ((sphereProductForm_isSymplectic D).isNondegenerate)).comp hPair).mdifferentiableAt (by simp)).hasMFDerivAt
    have hL : HasMFDerivAt (sphereProductModel D) 𝓘(ℝ, (D → Vec3)) (sphereProductInclusion D) (g y) L :=
      ((sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)).hasMFDerivAt
    have hGO : HasMFDerivAt 𝓘(ℝ, (D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D)
        (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ g (T.tube (p,a))) 0 (G.comp U) :=
      HasMFDerivAt.comp (f := fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ T.tube (p,a))
        (g := g) (0 : (D → EuclideanSpace ℝ (Fin 2))) hG hOld
    have hLGO : HasMFDerivAt 𝓘(ℝ, (D → EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, (D → Vec3))
        (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ τ (p,a)) 0 (L.comp (G.comp U)) :=
      HasMFDerivAt.comp (f := fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ g (T.tube (p,a)))
        (g := sphereProductInclusion D) (0 : (D → EuclideanSpace ℝ (Fin 2))) hL hGO
    have hActual : HasFDerivAt (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ τ (p,a)) (L.comp (G.comp U)) 0 :=
      hLGO.hasFDerivAt
    have hD : B p = L.comp (G.comp U) := hF.fderiv.symm.trans hActual.fderiv
    have hCenter : stripMap (T.map 0) p = y := by
      simpa only [map_zero,_root_.zero_apply,y] using T.stripMap_eq_tube T.zero_mem_region hp'
    have hFrame (v : (D → EuclideanSpace ℝ (Fin 2))) : ((T.frame 0 p).symm v : (D → EuclideanSpace ℝ (Fin 2))) = U v := by
      let z := T.value (0 : StripW1p δ planes 4) ⟨p,hp'⟩
      have hz : z = 0 := by simp [z]
      have hball : z ∈ ball (0 : (D → EuclideanSpace ℝ (Fin 2))) T.radius := T.value_ball T.zero_mem_region ⟨p,hp'⟩
      have hx : ((T.frame 0 p).symm v : (D → EuclideanSpace ℝ (Fin 2))) =
          mfderiv 𝓘(ℝ,(D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D) (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ T.tube (p,a)) z v :=
        (congrArg (fun e : (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) ↦ e.symm v)
          (T.frame_eq_tubeFrame T.zero_mem_region hp')).trans
          (T.tube_frame_symm p z hball v)
      exact hx.trans (congrArg (fun w : (D → EuclideanSpace ℝ (Fin 2)) ↦
        (mfderiv 𝓘(ℝ,(D → EuclideanSpace ℝ (Fin 2))) (sphereProductModel D)
          (fun a : (D → EuclideanSpace ℝ (Fin 2)) ↦ T.tube (p,a)) w) v) hz)
    rw [hD]
    apply ContinuousLinearMap.ext
    intro v
    unfold oldStripBackwardAmbient
    rw [hCenter]
    change L (G (U v)) = L (G ((T.frame 0 p).symm v))
    rw [hFrame v]
  have hSm : ContDiffOn ℝ ∞ (oldStripBackwardAmbient A T t₀) K :=
    hSmB.congr fun p hp ↦ (hEq hp).symm
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hSm.continuousOn_fderivWithin hKU (by simp))
  let C := max 0 M
  refine ⟨hSm,C,le_max_left _ _,fun p hp q hq ↦ ?_⟩
  exact hCv.norm_image_sub_le_of_norm_fderivWithin_le (hSm.differentiableOn (by simp))
    (fun z hz ↦ (hM z hz).trans (le_max_right _ _)) hq hp

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_oldStripBackwardAmbient_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_oldStripBackwardAmbient_lipschitz
