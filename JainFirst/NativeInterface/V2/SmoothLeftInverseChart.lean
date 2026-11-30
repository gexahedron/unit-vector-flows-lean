module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A smooth global left inverse on an open source, with a smooth extension
near its image, gives an actual open chart in equal finite dimensions.
-/

open Filter Function Module Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]

/-- A smooth left inverse makes the derivative injective. In equal finite
dimensions the inverse function theorem gives an open image. -/
theorem isOpen_image_of_smooth_leftInverse {s : Set E} (hs : IsOpen s) (f : E → F) (g : F → E)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g (f x))
    (hgf : EqOn (g ∘ f) id s) (hdim : finrank ℝ E = finrank ℝ F) :
    IsOpen (f '' s) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hS := hs.mem_nhds hx
  have hF := ((hf x hx).contDiffAt hS).hasStrictFDerivAt_fderiv (by simp)
  have hG := (hg x hx).hasStrictFDerivAt_fderiv (by simp)
  have hEq : (g ∘ f) =ᶠ[𝓝 x] id := by
    filter_upwards [hS] with y hy
    exact hgf hy
  have hI : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hEq
  have hC := hG.hasFDerivAt.comp x hF.hasFDerivAt
  have hL := hC.unique hI
  have hInv : LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) :=
    fun v ↦ congrArg (fun L : E →L[ℝ] E ↦ L v) hL
  have hInj : Injective (fderiv ℝ f x) := hInv.injective
  have hSurj : Surjective (fderiv ℝ f x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hInj
  have hRange : (fderiv ℝ f x).range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  rw [← hF.map_nhds_eq_of_surj hRange]
  exact image_mem_map hS

/-- Assemble the actual open chart from its smooth map and its left inverse. -/
def openPartialHomeomorphOfSmoothLeftInverse {s : Set E} (hs : IsOpen s) (f : E → F) (g : F → E)
    (hf : ContDiffOn ℝ ∞ f s) (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g (f x))
    (hgf : EqOn (g ∘ f) id s) (hdim : finrank ℝ E = finrank ℝ F) :
    OpenPartialHomeomorph E F where
  toFun := f
  invFun := g
  source := s
  target := f '' s
  map_source' x hx := mem_image_of_mem _ hx
  map_target' _ hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [show g (f x) = x from hgf hx]
    exact hx
  left_inv' _ hx := hgf hx
  right_inv' _ hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [show g (f x) = x from hgf hx]
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hg x hx).continuousAt.continuousWithinAt
  open_source := hs
  open_target := isOpen_image_of_smooth_leftInverse hs f g hf hg hgf hdim

end JainFirst.NativeInterface.V2
