module

public import JainFirst.Unconditional.FixedContinuationChain.Sweep
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeBodyLoopActualSplice
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMeasuredRawTraceSplice

/-! Restore the physical traces along one strip. The endpoint sweeps
measure the change in angle and can be compared at either end of any
other strip with the same reading. -/

@[expose] public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti
open scoped unitInterval ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Unconditional.CrossBlock
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationActualIndex

variable {D : Type} [Fintype D] {n : ℕ}
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
attribute [local instance] complexEuclideanRealInnerProduct

open GraphTrace
set_option Elab.async false
local instance restoreRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance restoreAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance restoreSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

theorem restore_angle
    (Ω : SymplecticForm V) (e : Fibre ≃L[ℝ] V) (p : Target)
    (hComp : Ω.Compatible (AlmostComplexStructure.ofComplexModule V))
    (hΩ : ∀ x y, Ω (e x) (e y) = (ωE).eval₂ p x y)
    (gain : Bool → ℝ) (P N : Bool → ℝ → Submodule ℝ Fibre)
    (hRaw : ∀ b s, (N b s).map
      (continuationIndexSplicedShear (gain false) (gain true) (s,(edge b : ℝ))).toLinearMap = P b s)
    (A : Bool → I → CF) (hA : ∀ b, Continuous fun t ↦ (A b t : V →L[ℂ] V))
    (hLag : ∀ b t, Ω.IsLagrangian ((RealV).map ((A b t).toLinearMap.restrictScalars ℝ)))
    (hP : ∀ b s, (RealV).map ((A b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (N b s).map e.toLinearMap)
    (T : Bool → EndReading D n) (hTe : ∀ d, (T d).coords = e) (hTg : ∀ d, (T d).gain = gain d)
    (hT : ∀ d b, (RealV).map ((A b (edge d)).toLinearMap.restrictScalars ℝ) = (T d).plane b) :
    ∃ (B : Bool → I → CF) (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V))
      (α : Bool → ℝ),
      (∀ b s, (RealV).map ((B b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P b s).map e.toLinearMap) ∧ (∀ d, (T d).Sweeps (α d)) ∧
        complexBoundaryAngle B hB - complexBoundaryAngle A hA = α true - α false := by
  obtain ⟨k,hk,_,hl,hr⟩ := exists_continuationIndex_compactSpliceFibre (D := D) (gain false) (gain true)
  let S := actualMeasuredCompactSpliceGauge e k
  have hS (b : Bool) (x : I × I) : Ω.IsLagrangian
      (((RealV).map ((A b x.2).toLinearMap.restrictScalars ℝ)).map (S b x).toLinearMap) :=
    embeddedNativeIndexShear_map_lagrangian Ω e p hΩ
      ((x.1 : ℝ)*k (x.2,edge b)) _ (hLag b x.2)
  choose F hF hFP using fun b ↦
    exists_continuousComplexFrames_of_literal_realGauge Ω hComp
      (fun x : I × I ↦ A b x.2) ((hA b).comp continuous_snd)
      (S b) (actualMeasuredCompactSpliceGauge_continuous e k b) (hS b)
  let H₀ (s : I) (b : Bool) (t : I) := F b (s,t)
  have hc (s : I) (b : Bool) : Continuous fun t ↦ (H₀ s b t : V →L[ℂ] V) :=
    (hF b).comp (continuous_const.prodMk continuous_id)
  let E (d b : Bool) (t : I) := F b (t,edge d)
  have he (d b : Bool) : Continuous fun t ↦ (E d b t : V →L[ℂ] V) :=
    (hF b).comp (continuous_id.prodMk continuous_const)
  refine ⟨H₀ 1,hc 1,fun d ↦ complexBoundaryAngle (E d) (he d),?_,?_,?_⟩
  · intro b s
    let am := gain false
    let ap := gain true
    have hFin : S b (1,stripParameter s) =
        (e.symm.trans (continuationIndexFibreShearEquiv
          ((edge b : ℝ)*((1-Real.smoothTransition s)*am+Real.smoothTransition s*ap)))).trans e := by
      apply ContinuousLinearEquiv.ext
      funext z
      change e (continuationIndexFibreShear (1*k (stripParameter s,edge b)) (e.symm z)) =
        e (continuationIndexSplicedShear am ap (s,(edge b : ℝ)) (e.symm z))
      rw [one_mul]
      cases b
      · exact congrArg e (DFunLike.congr_fun (hk s chordStart) (e.symm z))
      · exact congrArg e (DFunLike.congr_fun (hk s chordFinish) (e.symm z))
    unfold H₀
    rw [hFP,hFin]
    change (((RealV).map ((A b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map _) = _
    rw [hP]
    exact actualMeasuredSplice_rawTrace_readback e _ _ am ap b s (hRaw b s)
  · intro d
    refine ⟨E d,he d,?_,rfl⟩
    intro b t
    have hs : S b (t,edge d) = (T d).orbit b t := by
      unfold S actualMeasuredCompactSpliceGauge EndReading.orbit
      rw [hTe,hTg]
      have h : k (edge d,edge b) = (edge b : ℝ) * gain d := by
        cases d
        · cases b <;> exact hl _
        · cases b <;> exact hr _
      rw [h]
    unfold E
    rw [hFP,hs]
    exact congrArg (fun L : Submodule ℝ V ↦ L.map ((T d).orbit b t).toLinearMap) (hT d b)
  · have h0 : complexBoundaryAngle (H₀ 0) (hc 0) = complexBoundaryAngle A hA := by
      apply angle_of_same_planes
      intro b t
      unfold H₀
      rw [hFP,show S b (0,t) = _ from actualMeasuredCompactSpliceGauge_zero e k b t]
      exact Submodule.map_id _
    rw [← h0]
    exact angle_balance F hF

end JainFirst.Unconditional.FixedContinuationChain
