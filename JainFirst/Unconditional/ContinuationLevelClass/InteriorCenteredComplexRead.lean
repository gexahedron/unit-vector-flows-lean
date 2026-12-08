module

public import Mathlib.Analysis.Complex.Basic
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorCenteredRealRadius

/-! Read a literal complex coordinate from its fixed positive physical
affine rectangle. This factor uses only the real inverse already proved,
so the supported cap and the signed class can consume it unchanged. -/

@[expose] public noncomputable section

open Complex Set

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000

theorem native_supported_sphere_reads_physical_axis
    {M : Type*} {x y r s t : ℝ} (hr : 0 < r)
    (hs : s ∈ Icc (-1:ℝ) 1) (ht : t ∈ Icc (-1:ℝ) 1)
    (f : ℝ × ℝ → M) (sphere : ℂ → M)
    (hRead : ∀ z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r),
      f z = sphere (↑((z.1-x)/r) + ↑((z.2-y)/r)*Complex.I : ℂ)) :
    f (x+r*s,y+r*t) = sphere ((s:ℂ)+(t:ℂ)*Complex.I) := by
  obtain ⟨hmem,hx,hy⟩ := centered_real_radius_read (x := x) (y := y) hr hs ht
  exact (hRead _ hmem).trans
    (congrArg sphere (congrArg₂ (fun (u v : ℝ) ↦ (u:ℂ)+(v:ℂ)*Complex.I) hx hy))

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_supported_sphere_reads_physical_axis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_supported_sphere_reads_physical_axis
