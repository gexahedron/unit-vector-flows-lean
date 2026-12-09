module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
public import JainFirst.Floer.RoundDiscProductEquatorFrame
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundDiscProductEquatorFrame
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-! Compact two-sided control of the actual inverse vertical moving-sphere
frame.  The bounds are obtained from the literal inclusion differential in
the original round sphere metric, not from an assumed frame estimate. -/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 145000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "L" => roundDiscEquatorModelLinear
local notation "t" => roundTorusMovingHemisphereDiscPhysicalFibre
local notation "B" => roundTorusMovingHemisphereDiscFrameAt
local notation "K" => closedDisc
/-- The open transverse domain of the same selected physical fibre. -/
def roundTorusMovingHemisphereDiscFibreDomain : Set (ℂ × F) := {w | ‖L w.2‖ < 1}

local notation "U" => roundTorusMovingHemisphereDiscFibreDomain

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
private local instance : T2Space Vec3 := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 3)))

theorem contMDiffOn_roundTorusMovingHemisphereDiscPhysicalFibre (a : Circle) :
    ContMDiffOn 𝓘(ℝ, ℂ × F) (𝓡 2) ∞ (fun w : ℂ × F ↦ t a w.1 w.2) U := by
  have hre : ContDiff ℝ ∞ (fun w : ℂ × F ↦ (w.1, L w.2)) :=
    contDiff_fst.prodMk ((L).toContinuousLinearMap.contDiff.comp contDiff_snd)
  have hc := (contDiffOn_roundTorusMovingHemisphereDiscCoordinate a).comp hre.contDiffOn
    (show MapsTo (fun w : ℂ × F ↦ (w.1, L w.2)) U {w | ‖w.2‖ < 1} from fun _ hw ↦ hw)
  have hS : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ roundTorusMovingHemisphereDiscSpherePoint
      (univ : Set ℂ) := contMDiff_roundTorusMovingHemisphereDiscSpherePoint.contMDiffOn
  exact hS.comp hc.contMDiffOn (fun _ _ ↦ mem_univ _)

theorem exists_roundTorusMovingHemisphereDiscFrameAt_bounds (a : Circle) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (_hz : z ∈ K) (s : F) (_hs : ‖s‖ < 1 / 2)
      (hs' : ‖L s‖ < 1) (v : TangentSpace (𝓡 2) (t a z s)),
      ‖B a z s hs' v‖ ≤ C * ‖tangentSpaceCastModel (𝓡 2) _ v‖ ∧
        ‖tangentSpaceCastModel (𝓡 2) _ v‖ ≤ C * ‖B a z s hs' v‖ := by
  let i : UnitSphere → Vec3 := Subtype.val
  let g : ℂ × F → Vec3 := fun p ↦ i (t a p.1 p.2)
  let e : F →L[ℝ] (ℂ × F) := ContinuousLinearMap.inr ℝ ℂ F
  let D (p : ℂ × F) : F →L[ℝ] Vec3 := (fderiv ℝ g p).comp e
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ i := contMDiff_coe_sphere
  have ht := contMDiffOn_roundTorusMovingHemisphereDiscPhysicalFibre a
  have hg : ContDiffOn ℝ ∞ g U := (hi.comp_contMDiffOn ht).contDiffOn
  have hU : IsOpen U := isOpen_lt (((L).continuous.comp continuous_snd).norm) continuous_const
  have hD : ContinuousOn D U :=
    (hg.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const
  have hnorm (p : ℂ × F) (hp : p ∈ U) (v : F) :
      ‖D p v‖ = ‖tangentSpaceCastModel (𝓡 2) (t a p.1 p.2) ((B a p.1 p.2 hp).symm v)‖ := by
    have hG := ((hg p hp).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    have hE : HasFDerivAt (fun s : F ↦ (p.1, s)) e p.2 := by
      exact (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have h := hG.hasFDerivAt.comp p.2 hE
    have hh := ((hi (t a p.1 p.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.2
      (roundTorusMovingHemisphereDiscFrameAt_derivative a p.1 p.2 hp)
    rw [show D p = fderiv ℝ (i ∘ t a p.1) p.2 from h.fderiv.symm, hh.hasFDerivAt.fderiv]
    exact Floer.V4.norm_mvfderiv_unitSphere_coe _ _
  let C₀ := K ×ˢ closedBall (0 : F) (1 / 2)
  have hSub : C₀ ⊆ U := by
    intro w hw
    change ‖L w.2‖ < 1
    rw [show ‖L w.2‖ = ‖w.2‖ from Complex.orthonormalBasisOneI.repr.symm.norm_map w.2]
    exact (mem_closedBall_zero_iff.1 hw.2).trans_lt (by norm_num)
  have hInjective (p : ℂ × F) (hp : p ∈ C₀) : Injective (D p) := by
    apply (D p).toLinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    change D p v = 0 at hv
    have H := hnorm p (hSub hp) v
    rw [hv, norm_zero, eq_comm, norm_eq_zero] at H
    exact (B a p.1 p.2 (hSub hp)).symm.injective
      ((tangentSpaceCastModel (𝓡 2) (t a p.1 p.2)).injective (by simpa only [map_zero] using H))
  obtain ⟨C, hC, hbound⟩ := Floer.V4.exists_norm_bounds_of_compact_injective_family
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : F) (1 / 2))) D
    (hD.mono hSub) hInjective
  refine ⟨C, hC, fun z hz s hs hs' v ↦ ?_⟩
  have H := hbound (z, s) ⟨hz, mem_closedBall_zero_iff.2 hs.le⟩ (B a z s hs' v)
  rw [hnorm (z, s) hs', ContinuousLinearEquiv.symm_apply_apply] at H
  exact ⟨H.2, H.1⟩

end JainFirst.NativeInterface.V2
