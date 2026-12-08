module
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeBodyLoopActualSplice
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMeasuredRawTraceSplice
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryFrames

/-! Restore the actual raw planes in the same measured analytic loop,
not just a homotopic family lacking native trace witnesses. -/

@[expose] public noncomputable section

open Function Manifold Matrix Matrix.UnitaryGroup Set TauCeti
open scoped unitInterval ContDiff ENNReal Manifold RealInnerProductSpace

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option Elab.async false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D] {n : ℕ}
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "X" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" => EuclideanSpace ℂ (Fin (n+1))
local notation "RealH" => realSubspace (Fin (n+1))
local notation "endFace" b:max => ite (b = true) chordFinish chordStart
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- Both restored analytic frames now span the original finite trace
planes in the original measured coordinates. The same physical compact
splice and its exact phase degree are retained. -/
theorem exists_selectedOrderedEnds_restoredTraceLoop
    (P₀ P₁ N₀ N₁ : Bool → ℝ → Submodule ℝ Fibre)
    (e₀ e₁ : Fibre ≃L[ℝ] H) (p₀ p₁ : X)
    (Ω₀ Ω₁ : SymplecticForm H)
    (hComp₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule H))
    (hComp₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule H))
    (hI₀ : ∀ x y, Ω₀ (e₀ x) (e₀ y) = (ωE).eval₂ p₀ x y)
    (hI₁ : ∀ x y, Ω₁ (e₁ x) (e₁ y) = (ωE).eval₂ p₁ x y)
    (am ap : ℝ)
    (hRaw₀ : ∀ b s, (N₀ b s).map
      (continuationIndexSplicedShear am ap (s,(endFace b : ℝ))).toLinearMap = P₀ b s)
    (hRaw₁ : ∀ b s, (N₁ b s).map
      (continuationIndexSplicedShear am ap (s,(endFace b : ℝ))).toLinearMap = P₁ b s)
    (A₀ A₁ : Bool → ChordInterval → H ≃L[ℂ] H)
    (hA₀ : ∀ b, Continuous fun t ↦ (A₀ b t : H →L[ℂ] H))
    (hA₁ : ∀ b, Continuous fun t ↦ (A₁ b t : H →L[ℂ] H))
    (hB₀ : ∀ b s, (RealH).map ((A₀ b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (N₀ b s).map e₀.toLinearMap)
    (hB₁ : ∀ b s, (RealH).map ((A₁ b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (N₁ b s).map e₁.toLinearMap)
    (hLag₀ : ∀ b t, Ω₀.IsLagrangian ((RealH).map ((A₀ b t).toLinearMap.restrictScalars ℝ)))
    (hLag₁ : ∀ b t, Ω₁.IsLagrangian ((RealH).map ((A₁ b t).toLinearMap.restrictScalars ℝ)))
    (V : Bool → Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (C : Bool → Fibre ≃L[ℝ] Fibre)
    (hC : ∀ d a x, C d (continuationIndexFibreShear a x) = continuationIndexFibreShear a (C d x))
    (hU : ∀ d x, stripUnitaryComplexFrame (V d) (e₀ x) = e₁ (C d x))
    (hEnd : ∀ d j, ((RealH).map ((A₀ j (endFace d)).toLinearMap.restrictScalars ℝ)).map
        ((stripUnitaryComplexFrame (V d)).toLinearMap.restrictScalars ℝ) =
      (RealH).map ((A₁ j (endFace d)).toLinearMap.restrictScalars ℝ))
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase A₀ A₁ t) :
    ∃ (B₀ B₁ : Bool → ChordInterval → H ≃L[ℂ] H) (Θ : Path (1 : Circle) 1),
      (∀ j s, (RealH).map ((B₀ j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P₀ j s).map e₀.toLinearMap) ∧
      (∀ j s, (RealH).map ((B₁ j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P₁ j s).map e₁.toLinearMap) ∧
      (∀ t, Θ t = relativeComplexFramePhase B₀ B₁ t) ∧
      Circle.degree Γ = Circle.degree Θ := by
  obtain ⟨B₀,B₁,Θ,hΘ₀,hΘ₁,hΘ,hDeg⟩ :=
    exists_relativeBodyLoop_of_actual_native_splice Ω₀ Ω₁ e₀ e₁ p₀ p₁ hComp₀ hComp₁ hI₀ hI₁
      A₀ A₁ hA₀ hA₁ hLag₀ hLag₁ (fun d ↦ stripUnitaryComplexFrame (V d)) C hU hC hEnd am ap Γ hΓ
  have hΘ'₀ (j : Bool) (s : ℝ) : (RealH).map ((B₀ j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (P₀ j s).map e₀.toLinearMap := by
    rw [hΘ₀,hB₀]
    exact actualMeasuredSplice_rawTrace_readback e₀ _ _ am ap j s (hRaw₀ j s)
  have hΘ'₁ (j : Bool) (s : ℝ) : (RealH).map ((B₁ j (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (P₁ j s).map e₁.toLinearMap := by
    rw [hΘ₁,hB₁]
    exact actualMeasuredSplice_rawTrace_readback e₁ _ _ am ap j s (hRaw₁ j s)
  exact ⟨B₀,B₁,Θ,hΘ'₀,hΘ'₁,hΘ,hDeg⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_selectedOrderedEnds_restoredTraceLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_selectedOrderedEnds_restoredTraceLoop

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
