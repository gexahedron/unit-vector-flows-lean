module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorConstantCut
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorNativeCircleCoordinates

/-! One actual constant circular plateau gives actual inside and
complementary fillings of the same physical map. Both are read on the
same physical enclosing square, enabling later integral excision
without a second independently chosen class or representative. -/

@[expose] public noncomputable section

open Complex Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

theorem exists_native_physical_plateau_fills
    {M : Type} [TopologicalSpace M] (f : C(ℝ × ℝ,M))
    {x y r : ℝ} (hr : 0 < r)
    (p : M) (hPlateau : ∀ z : ℝ × ℝ, ‖nativeCircleRead x y r z‖ ∈ Icc (1:ℝ) 2 → f z = p) :
    ∃ g : C(ℝ × ℝ,M), ∃ sphere : C(OnePoint ℂ,M),
      (∀ z : ℝ × ℝ, 1 ≤ ‖nativeCircleRead x y r z‖ → g z = f z) ∧
      (∀ z : ℝ × ℝ, ‖nativeCircleRead x y r z‖ ≤ 1 → g z = p) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → sphere z = f (nativeCircleWrite x y r z)) ∧
      sphere OnePoint.infty = p ∧
      (∀ z : ℂ, 1 ≤ ‖z‖ → sphere z = p) ∧
      (∀ z : ℝ × ℝ, z.1 ≤ x-r ∨ x+r ≤ z.1 ∨ z.2 ≤ y-r ∨ y+r ≤ z.2 → f z = g z) ∧
      (∀ z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r), g z = p) ∧
      (∀ z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r), f z = sphere (nativeCircleRead x y r z)) := by
  let R := nativeCircleRead x y r
  let W := nativeCircleWrite x y r
  have hWR (z : ℝ × ℝ) : W (R z) = z := nativeCircleWrite_read x y r hr.ne' z
  have hRW (z : ℂ) : R (W z) = z := nativeCircleRead_write x y r hr.ne' z
  obtain ⟨sphere,outside,hInf,hIn,hOut⟩ := exists_interior_pinch_filled_sphere (f.comp W) 0 1 p (by
    intro z h
    rw [sub_zero] at h
    change f (W z) = p
    apply hPlateau (W z)
    change ‖R (W z)‖ ∈ Icc (1:ℝ) 2
    rw [hRW z,h]
    exact ⟨le_rfl,one_le_two⟩)
  let g := outside.comp R
  have hExterior (z : ℝ × ℝ) (hz : 1 ≤ ‖R z‖) : g z = f z := by
    have h : g z = f (W (R z)) := (hOut (R z) (by simpa only [sub_zero] using hz)).2
    exact h.trans (congrArg f (hWR z))
  have hInterior (z : ℝ × ℝ) (hz : ‖R z‖ ≤ 1) : g z = p :=
    (hIn (R z) (by simpa only [sub_zero] using hz)).2
  have hCorners (z : ℝ × ℝ)
      (hz : z.1 ≤ x-r ∨ x+r ≤ z.1 ∨ z.2 ≤ y-r ∨ y+r ≤ z.2) : 1 ≤ ‖R z‖ :=
    nativeCircleRead_norm_one_le_of_outside_square hr z hz
  have hBox (z : ℝ × ℝ) (hz : z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r)) :
      ‖R z‖ ≤ 2 := nativeCircleRead_norm_le_two_on_square hr z hz
  have hBoxG (z : ℝ × ℝ) (hz : z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r)) : g z = p := by
    by_cases h : ‖R z‖ ≤ 1
    · exact (hIn (R z) (by simpa only [sub_zero] using h)).2
    · exact (hExterior z (le_of_not_ge h)).trans (hPlateau z ⟨le_of_not_ge h,hBox z hz⟩)
  have hBoxF (z : ℝ × ℝ) (hz : z ∈ Icc (x-r) (x+r) ×ˢ Icc (y-r) (y+r)) :
      f z = sphere (R z) := by
    by_cases h : ‖R z‖ ≤ 1
    · exact ((hIn (R z) (by simpa only [sub_zero] using h)).1.trans (congrArg f (hWR z))).symm
    · exact (hPlateau z ⟨le_of_not_ge h,hBox z hz⟩).trans
        ((hOut (R z) (by simpa only [sub_zero] using le_of_not_ge h)).1.symm)
  have hSphereIn (z : ℂ) (hz : ‖z‖ ≤ 1) : sphere z = f (W z) :=
    (hIn z (by simpa only [sub_zero] using hz)).1
  have hSphereOut (z : ℂ) (hz : 1 ≤ ‖z‖) : sphere z = p :=
    (hOut z (by simpa only [sub_zero] using hz)).1
  exact ⟨g,sphere,hExterior,hInterior,hSphereIn,hInf,hSphereOut,
    fun z hz ↦ (hExterior z (hCorners z hz)).symm,hBoxG,hBoxF⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_native_physical_plateau_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_native_physical_plateau_fills
