module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactSplice
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMeasuredCompactSpliceGauge
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMeasuredScalarShear
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeBodyLoopShearTransport

/-! Undo the one original complementary planar splice on two normalized
state operators with the same ordered ends. No weight or geometric cap
is chosen during the path. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option Elab.async false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D] {n : ℕ}
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "RealV" => realSubspace (Fin n)
local notation "endFace" b:max => ite (b = true) chordFinish chordStart
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- Preserve the relative index winding while undoing the same genuine
two-end splice. Endpoint frame comparison is transported from the
original real selected frames; commutation with the planar scalar
shear ensures that both labelled planes still close at each end. -/
theorem exists_relativeBodyLoop_of_actual_native_splice
    (Ω₀ Ω₁ : SymplecticForm V) (e₀ e₁ : Fibre ≃L[ℝ] V) (p₀ p₁ : Target)
    (hComp₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule V))
    (hComp₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule V))
    (hΩ₀ : ∀ x y, Ω₀ (e₀ x) (e₀ y) = (ωE).eval₂ p₀ x y)
    (hΩ₁ : ∀ x y, Ω₁ (e₁ x) (e₁ y) = (ωE).eval₂ p₁ x y)
    (A₀ A₁ : Bool → ChordInterval → V ≃L[ℂ] V)
    (hA₀ : ∀ b, Continuous fun t ↦ (A₀ b t : V →L[ℂ] V))
    (hA₁ : ∀ b, Continuous fun t ↦ (A₁ b t : V →L[ℂ] V))
    (hP₀ : ∀ b t, Ω₀.IsLagrangian ((RealV).map ((A₀ b t).toLinearMap.restrictScalars ℝ)))
    (hP₁ : ∀ b t, Ω₁.IsLagrangian ((RealV).map ((A₁ b t).toLinearMap.restrictScalars ℝ)))
    (U : Bool → V ≃L[ℂ] V) (C : Bool → Fibre ≃L[ℝ] Fibre)
    (hU : ∀ d x, U d (e₀ x) = e₁ (C d x))
    (hC : ∀ d (a : ℝ) x, C d (continuationIndexFibreShear a x) =
      continuationIndexFibreShear a (C d x))
    (hEnd : ∀ d b, ((RealV).map ((A₀ b (endFace d)).toLinearMap.restrictScalars ℝ)).map
      ((U d).toLinearMap.restrictScalars ℝ) = (RealV).map ((A₁ b (endFace d)).toLinearMap.restrictScalars ℝ))
    (am ap : ℝ)
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase A₀ A₁ t) :
    ∃ (B₀ B₁ : Bool → ChordInterval → V ≃L[ℂ] V) (Θ : Path (1 : Circle) 1),
      (∀ b s, ((RealV).map ((B₀ b (stripParameter s)).toLinearMap.restrictScalars ℝ)) =
        ((RealV).map ((A₀ b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
          ((e₀.symm.trans (continuationIndexFibreShearEquiv
            ((endFace b : ℝ) * ((1-Real.smoothTransition s)*am+Real.smoothTransition s*ap)))).trans e₀).toLinearMap) ∧
      (∀ b s, ((RealV).map ((B₁ b (stripParameter s)).toLinearMap.restrictScalars ℝ)) =
        ((RealV).map ((A₁ b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
          ((e₁.symm.trans (continuationIndexFibreShearEquiv
            ((endFace b : ℝ) * ((1-Real.smoothTransition s)*am+Real.smoothTransition s*ap)))).trans e₁).toLinearMap) ∧
      (∀ t, Θ t = relativeComplexFramePhase B₀ B₁ t) ∧ Circle.degree Γ = Circle.degree Θ := by
  obtain ⟨k,hk,_,_,_⟩ := exists_continuationIndex_compactSpliceFibre (D := D) am ap
  let S (e : Fibre ≃L[ℝ] V) (b : Bool) (x : ChordInterval × ChordInterval) :=
    actualMeasuredCompactSpliceGauge e k b x
  have hLag₀ (b : Bool) (x : ChordInterval × ChordInterval) :
      Ω₀.IsLagrangian (((RealV).map ((A₀ b x.2).toLinearMap.restrictScalars ℝ)).map
        (S e₀ b x).toLinearMap) :=
    embeddedNativeIndexShear_map_lagrangian Ω₀ e₀ p₀ hΩ₀
      ((x.1 : ℝ)*k (x.2,endFace b)) _ (hP₀ b x.2)
  have hLag₁ (b : Bool) (x : ChordInterval × ChordInterval) :
      Ω₁.IsLagrangian (((RealV).map ((A₁ b x.2).toLinearMap.restrictScalars ℝ)).map
        (S e₁ b x).toLinearMap) :=
    embeddedNativeIndexShear_map_lagrangian Ω₁ e₁ p₁ hΩ₁
      ((x.1 : ℝ)*k (x.2,endFace b)) _ (hP₁ b x.2)
  obtain ⟨B₀,B₁,Θ,hB₀,hB₁,hΘ,hdegree⟩ :=
    exists_relativeBodyLoop_of_same_ordered_realGauge Ω₀ Ω₁ hComp₀ hComp₁ A₀ A₁ hA₀ hA₁
      (S e₀) (S e₁)
      (actualMeasuredCompactSpliceGauge_continuous e₀ k) (actualMeasuredCompactSpliceGauge_continuous e₁ k)
      (actualMeasuredCompactSpliceGauge_zero e₀ k) (actualMeasuredCompactSpliceGauge_zero e₁ k)
      hLag₀ hLag₁
      U hEnd (fun τ d b x ↦ actualMeasuredCompactSpliceGauge_common_end e₀ e₁ k
        ((U d).restrictScalars ℝ) (C d) (hU d) (hC d) b (τ,endFace d) x) Γ hΓ
  have hFin (e : Fibre ≃L[ℝ] V) (b : Bool) (s : ℝ) :
      S e b (1,stripParameter s) =
        (e.symm.trans (continuationIndexFibreShearEquiv
          ((endFace b : ℝ)*((1-Real.smoothTransition s)*am+Real.smoothTransition s*ap)))).trans e := by
    apply ContinuousLinearEquiv.ext
    funext z
    change e (continuationIndexFibreShear (1*k (stripParameter s,endFace b)) (e.symm z)) =
      e (continuationIndexSplicedShear am ap (s,(endFace b : ℝ)) (e.symm z))
    rw [one_mul]
    cases b
    · exact congrArg e (DFunLike.congr_fun (hk s chordStart) (e.symm z))
    · exact congrArg e (DFunLike.congr_fun (hk s chordFinish) (e.symm z))
  exact ⟨B₀,B₁,Θ,fun b s ↦ (hB₀ b (stripParameter s)).trans (by rw [hFin]),
    fun b s ↦ (hB₁ b (stripParameter s)).trans (by rw [hFin]), hΘ,hdegree⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_relativeBodyLoop_of_actual_native_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_relativeBodyLoop_of_actual_native_splice

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

