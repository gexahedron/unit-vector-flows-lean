module

public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames
import all JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-!
# The finite index window and the actual unfrozen boundary winding

The window used by the strip operator index theorem has the same degree as the
relative phase of the original boundary planes on the native compactification.
The proof first compactifies the plateau frames and then removes the actual
freezing gauges by their extensions over the two squares. It uses neither a
matching orientation of the end frames nor a conjugation of the axial gauge.
-/

public noncomputable section

open Complex Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Native.StripAnalysis

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Pt" => ℝ × ℝ
local notation "edge" b:max => (if b then (1 : I) else 0)

/-- The actual original boundary planes admit compactified complex frames whose
relative squared-determinant winding is exactly the finite-window winding of
the independently frozen unitary frames. All complex frames are constructed by
undoing the supplied actual freezing gauges. -/
theorem exists_unfrozen_stripRelativeLoop {n : ℕ}
    (P₀ P₁ : Bool → ℝ → Submodule ℝ (H n))
    (A₀ A₁ : Pt → H n →L[ℝ] H n) (hA₀ : Continuous A₀) (hA₁ : Continuous A₁)
    (hInv₀ : ∀ z, (A₀ z).IsInvertible) (hInv₁ : ∀ z, (A₁ z).IsInvertible)
    (hJ₀ : ∀ z x, A₀ z (Complex.I • x) = Complex.I • A₀ z x)
    (hJ₁ : ∀ z x, A₁ z (Complex.I • x) = Complex.I • A₁ z x)
    {κ₀ κ₁ N₀ N₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hNear₀ : ∀ z ∈ closedStrip, ‖A₀ z - 1‖ ≤ N₀ * Real.exp (-κ₀ * |z.1|))
    (hNear₁ : ∀ z ∈ closedStrip, ‖A₁ z - 1‖ ≤ N₁ * Real.exp (-κ₁ * |z.1|))
    (F₀ F₁ : Bool → ℝ → U n) (hF₀ : ∀ b, Continuous (F₀ b)) (hF₁ : ∀ b, Continuous (F₁ b))
    (hFP₀ : ∀ b s, (F₀ b s : Mat n).realImage =
      (P₀ b s).map (A₀ (s, if b then 1 else 0)).toLinearMap)
    (hFP₁ : ∀ b s, (F₁ b s : Mat n).realImage =
      (P₁ b s).map (A₁ (s, if b then 1 else 0)).toLinearMap)
    (W₀ W₁ : Bool → Bool → U n) (R : ℝ)
    (hTail₀ : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₀ b s = W₀ b d)
    (hTail₁ : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₁ b s = W₁ b d)
    (γ : Path (1 : Circle) 1)
    (hγ : ∀ t, γ t = stripPairSquaredDeterminant F₀ F₁ (stripFrameTime R t)) :
    ∃ (E₀ E₁ : Bool → I → H n ≃L[ℂ] H n) (Γ : Path (1 : Circle) 1),
      (∀ b, Continuous fun t ↦ (E₀ b t : H n →L[ℂ] H n)) ∧
      (∀ b, Continuous fun t ↦ (E₁ b t : H n →L[ℂ] H n)) ∧
      (∀ b s, (realSubspace (Fin n)).map
        ((E₀ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P₀ b s) ∧
      (∀ b s, (realSubspace (Fin n)).map
        ((E₁ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P₁ b s) ∧
      (∀ b, E₀ b 0 = stripUnitaryComplexFrame (W₀ b false)) ∧
      (∀ b, E₀ b 1 = stripUnitaryComplexFrame (W₀ b true)) ∧
      (∀ b, E₁ b 0 = stripUnitaryComplexFrame (W₁ b false)) ∧
      (∀ b, E₁ b 1 = stripUnitaryComplexFrame (W₁ b true)) ∧
      (∀ t, Γ t = relativeComplexFramePhase E₀ E₁ t) ∧ Circle.degree γ = Circle.degree Γ := by
  obtain ⟨G₀, B₀, E₀, hG₀, _, hGL₀, hGR₀, hBs₀, hBL₀, hBR₀, hE₀, hEc₀, hEP₀, hEL₀, hER₀⟩ :=
    exists_unfrozen_stripBoundaryFrames P₀ A₀ hA₀ hInv₀ hJ₀ hκ₀ hNear₀ F₀ hF₀ hFP₀ W₀ R hTail₀
  obtain ⟨G₁, B₁, E₁, hG₁, _, hGL₁, hGR₁, hBs₁, hBL₁, hBR₁, hE₁, hEc₁, hEP₁, hEL₁, hER₁⟩ :=
    exists_unfrozen_stripBoundaryFrames P₁ A₁ hA₁ hInv₁ hJ₁ hκ₁ hNear₁ F₁ hF₁ hFP₁ W₁ R hTail₁
  let Bc₀ (b : Bool) (t : I) := stripUnitaryComplexFrame (B₀ b t)
  let Bc₁ (b : Bool) (t : I) := stripUnitaryComplexFrame (B₁ b t)
  have hBc₀ (b : Bool) : Continuous fun t ↦ (Bc₀ b t : H n →L[ℂ] H n) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B₀ b).continuous
  have hBc₁ (b : Bool) : Continuous fun t ↦ (Bc₁ b t : H n →L[ℂ] H n) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B₁ b).continuous
  have hleft : stripPairSquaredDeterminant F₀ F₁ (-R) = 1 := by
    have h := (hγ 0).symm.trans γ.source
    simpa only [stripFrameTime_zero] using h
  have hright : stripPairSquaredDeterminant F₀ F₁ R = 1 := by
    have h := (hγ 1).symm.trans γ.target
    simpa only [stripFrameTime_one] using h
  have hBL : relativeComplexFramePhase Bc₀ Bc₁ 0 = 1 := by
    simpa only [stripPairSquaredDeterminant, relativeComplexFramePhase, Bc₀, Bc₁,
      complexFrameSquaredPhase_stripUnitary, hBL₀, hBL₁,
      hTail₀ false false (-R) le_rfl, hTail₀ true false (-R) le_rfl,
      hTail₁ false false (-R) le_rfl, hTail₁ true false (-R) le_rfl] using hleft
  have hBR : relativeComplexFramePhase Bc₀ Bc₁ 1 = 1 := by
    simpa only [stripPairSquaredDeterminant, relativeComplexFramePhase, Bc₀, Bc₁,
      complexFrameSquaredPhase_stripUnitary, hBR₀, hBR₁,
      hTail₀ false true R le_rfl, hTail₀ true true R le_rfl,
      hTail₁ false true R le_rfl, hTail₁ true true R le_rfl] using hright
  let Λ : Path (1 : Circle) 1 :=
    ⟨⟨relativeComplexFramePhase Bc₀ Bc₁, continuous_relativeComplexFramePhase Bc₀ Bc₁ hBc₀ hBc₁⟩, hBL, hBR⟩
  have hΓL : relativeComplexFramePhase E₀ E₁ 0 = 1 := by
    simpa only [relativeComplexFramePhase, Bc₀, Bc₁, hEL₀, hEL₁, hBL₀, hBL₁] using hBL
  have hΓR : relativeComplexFramePhase E₀ E₁ 1 = 1 := by
    simpa only [relativeComplexFramePhase, Bc₀, Bc₁, hER₀, hER₁, hBR₀, hBR₁] using hBR
  let Γ : Path (1 : Circle) 1 :=
    ⟨⟨relativeComplexFramePhase E₀ E₁, continuous_relativeComplexFramePhase E₀ E₁ hEc₀ hEc₁⟩, hΓL, hΓR⟩
  have hΛ (s : ℝ) : Λ (stripParameter s) = stripPairSquaredDeterminant F₀ F₁ s := by
    change relativeComplexFramePhase Bc₀ Bc₁ (stripParameter s) = _
    simp only [relativeComplexFramePhase, Bc₀, Bc₁, hBs₀, hBs₁,
      complexFrameSquaredPhase_stripUnitary, stripPairSquaredDeterminant]
  have hTailL (s : ℝ) (hs : s ≤ -R) : stripPairSquaredDeterminant F₀ F₁ s = 1 := by
    simpa only [stripPairSquaredDeterminant,
      hTail₀ false false s hs, hTail₀ true false s hs,
      hTail₁ false false s hs, hTail₁ true false s hs,
      hTail₀ false false (-R) le_rfl, hTail₀ true false (-R) le_rfl,
      hTail₁ false false (-R) le_rfl, hTail₁ true false (-R) le_rfl] using hleft
  have hTailR (s : ℝ) (hs : R ≤ s) : stripPairSquaredDeterminant F₀ F₁ s = 1 := by
    simpa only [stripPairSquaredDeterminant,
      hTail₀ false true s hs, hTail₀ true true s hs,
      hTail₁ false true s hs, hTail₁ true true s hs,
      hTail₀ false true R le_rfl, hTail₀ true true R le_rfl,
      hTail₁ false true R le_rfl, hTail₁ true true R le_rfl] using hright
  have hWindow : Circle.degree γ = Circle.degree Λ :=
    degree_stripPlateauWindow_eq_compactification Λ γ (stripPairSquaredDeterminant F₀ F₁) R hΛ hγ hTailL hTailR
  have hComp₀ : (fun b t ↦ (E₀ b t).trans (G₀ (t, edge b))) = Bc₀ := by
    funext b t
    rw [hE₀]
    apply ContinuousLinearEquiv.ext
    funext x
    exact (G₀ (t, edge b)).apply_symm_apply _
  have hComp₁ : (fun b t ↦ (E₁ b t).trans (G₁ (t, edge b))) = Bc₁ := by
    funext b t
    rw [hE₁]
    apply ContinuousLinearEquiv.ext
    funext x
    exact (G₁ (t, edge b)).apply_symm_apply _
  have hUnfreeze : Circle.degree Λ = Circle.degree Γ := by
    apply degree_eq_of_relative_square_gauge Γ Λ
      (fun q ↦ complexFrameSquaredPhase (G₀ q)) (fun q ↦ complexFrameSquaredPhase (G₁ q))
      (hG₀.normalizedDet.pow 2) (hG₁.normalizedDet.pow 2)
      (fun t ↦ congrArg complexFrameSquaredPhase ((hGL₀ t).trans (hGL₁ t).symm))
      (fun t ↦ congrArg complexFrameSquaredPhase ((hGR₀ t).trans (hGR₁ t).symm))
    intro t
    have h := relativeComplexFramePhase_map_square E₀ E₁ G₀ G₁ t
    rw [hComp₀, hComp₁] at h
    exact h
  exact ⟨E₀, E₁, Γ, hEc₀, hEc₁, hEP₀, hEP₁, hEL₀, hER₀, hEL₁, hER₁,
    fun _ ↦ rfl, hWindow.trans hUnfreeze⟩

end JainFirst.Native.StripAnalysis
