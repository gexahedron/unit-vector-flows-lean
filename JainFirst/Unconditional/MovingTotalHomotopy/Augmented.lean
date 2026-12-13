module
public import JainFirst.Unconditional.MovingTotalHomotopy.Real

public import JainFirst.Unconditional.MovingEndInverse.LocalIsolation
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurveImplicit
public import JainFirst.Topology.ProperRay
public import JainFirst.Unconditional.RelativeParameterRegularity.Local
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Fredholm.Basic

/-! Use time as the coordinate at a regular stationary strip. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology TopologicalSpace
open scoped ContDiff Topology

namespace JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart

open JainFirst.Pairwise.TrineAmbient.GluingNativeCurve

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X P Y Z M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z]
  {time : Z → ℝ} {param : Z → P} {readout : Z → M}
  {F : X × (ℝ × P) → Y} {R : X × (ℝ × P) → M} {N : Set (X × (ℝ × P))}
  (C : OriginalZeroChart time param readout F R N)



variable [CompleteSpace X] [CompleteSpace Y]


theorem augmented_inverse {f : X × ℝ → Y} {D : X →L[ℝ] Y}
    (hs : ContDiffAt ℝ ∞ f (0,0))
    (hD : HasFDerivAt (fun x ↦ f (x,0)) D 0) (hb : Bijective D) :
    ∃ L : OpenPartialHomeomorph (X × ℝ) (Y × ℝ),
      (0,0) ∈ L.source ∧ ∀ x, L x = (f x,x.2) := by
  let B := fderiv ℝ f (0,0)
  have he : HasFDerivAt f B (0,0) := (hs.differentiableAt (by simp)).hasFDerivAt
  have hp : ∀ x, B (x,0) = D x := by
    have hh := he.comp (0 : X) ((hasFDerivAt_id (𝕜 := ℝ) (0 : X)).prodMk
      (hasFDerivAt_const (0 : ℝ) (0 : X) (𝕜 := ℝ)))
    intro x
    exact DFunLike.congr_fun (hh.unique hD) x
  let A := B.prod (ContinuousLinearMap.snd ℝ X ℝ)
  have ha : Bijective A := by
    constructor
    · rintro ⟨x,t⟩ ⟨y,u⟩ h
      change (B (x,t),t) = (B (y,u),u) at h
      obtain ⟨h₁,rfl⟩ := Prod.mk.inj h
      have h₂ : D (x-y) = 0 := by
        rw [← hp,show (x-y,(0 : ℝ)) = (x,t) - (y,t) by simp,map_sub,h₁,sub_self]
      rw [← map_zero D] at h₂
      rw [sub_eq_zero.mp (hb.1 h₂)]
    · rintro ⟨y,t⟩
      obtain ⟨x,hx⟩ := hb.2 (y - B (0,t))
      refine ⟨(x,t),Prod.ext ?_ rfl⟩
      change B (x,t) = y
      rw [show (x,t) = (x,(0 : ℝ)) + (0,t) by simp,map_add,hp,hx,sub_add_cancel]
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr ha.1)
    (LinearMap.range_eq_top.mpr ha.2)
  let g (x : X × ℝ) := (f x,x.2)
  have hg : ContDiffAt ℝ ∞ g (0,0) := hs.prodMk contDiffAt_snd
  have hd : HasFDerivAt g (e : X × ℝ →L[ℝ] Y × ℝ) (0,0) :=
    he.prodMk hasFDerivAt_snd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hg.toOpenPartialHomeomorph g hd hn,hg.mem_toOpenPartialHomeomorph_source hd hn,
    fun _ ↦ rfl⟩

end JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart
