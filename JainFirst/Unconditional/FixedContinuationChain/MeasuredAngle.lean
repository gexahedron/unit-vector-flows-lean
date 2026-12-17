module

public import JainFirst.Unconditional.FixedContinuationChain.Restore
public import JainFirst.Unconditional.FixedContinuationChain.EndIndex
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedOrderedEndsAnalyticFrame

/-! Absolute index of one measured end model in the restored physical
frames, using any simultaneous prescription of endpoint angles. -/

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
open JainFirst.Native.Slice.Block (stripConstantPrincipal)
set_option Elab.async false
local instance angleRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance angleAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance angleSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance angleFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

def modal (q : Fin (n+1) → ℝ) : ℝ :=
  ((∑ i, ⌊-q i / Real.pi⌋ : ℤ) : ℝ) * (2 * Real.pi) + 2 * ∑ i, q i

theorem measured_angle
    (Ω : SymplecticForm V) (e : Fibre ≃L[ℝ] V) (p : Target)
    (hω : ∀ x y, (inner ℂ x y).im = Ω x y)
    (hComp : Ω.Compatible (AlmostComplexStructure.ofComplexModule V))
    (hΩ : ∀ x y, Ω (e x) (e y) = (ωE).eval₂ p x y)
    (gain : Bool → ℝ) (P N : Bool → ℝ → Submodule ℝ Fibre)
    (hRaw : ∀ b s, (N b s).map
      (continuationIndexSplicedShear (gain false) (gain true) (s,(edge b : ℝ))).toLinearMap = P b s)
    (T : Bool → EndReading D n) (hTe : ∀ d, (T d).coords = e) (hTg : ∀ d, (T d).gain = gain d)
    (hTf : ∀ d, (T d).form = Ω)
    (M : StripEuclideanEndModel Ω 0 (fun b s ↦ (N b s).map e.toLinearMap) (fun d ↦ (T d).plane))
    (q : Bool → Fin (n+1) → ℝ) (hq : ∀ d, (T d).HasAngles (q d))
    (r : Bool → ℝ) (hr : ∀ d α, (T d).Sweeps α → α = r d) (k : ℤ)
    (hk : k = (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0
      (fun b s ↦ (N b s).map e.toLinearMap) 4).index) :
    ∃ (B : Bool → I → CF) (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V)),
      (∀ b s, (RealV).map ((B b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
        (P b s).map e.toLinearMap) ∧
      (k : ℝ) * (2 * Real.pi) = complexBoundaryAngle B hB +
        (modal (q false) + r false) - (modal (q true) + r true) := by
  let Q d := (T d).plane
  have hLag (d b : Bool) : Ω.IsLagrangian (Q d b) := by
    rw [← hTf d]
    exact (T d).lagrangian b
  obtain ⟨κ,hκ,hInv⟩ := exists_mixedStageCobordismRelativeEndpointPlaneGap Ω hComp Q hLag
    (fun d ↦ (T d).transverse)
  unfold EndReading.HasAngles at hq
  choose Z L K hZ hF using hq
  obtain ⟨A,hA,hAP,hAE,hIdx⟩ := prescribed_frames hω hComp M hLag le_rfl hκ hInv
    (fun b d ↦ Z d b) L K q (fun b d ↦ hZ d b) hF
  have hEnd (d b : Bool) : (RealV).map ((A b (edge d)).toLinearMap.restrictScalars ℝ) = Q d b := by
    cases d
    · exact hAE false b
    · exact hAE true b
  have hAL := orderedEnd_compactTrace_lagrangian Ω A _ Q M.lagrangian hLag hAP hEnd
  obtain ⟨B,hB,α,hBP,hα,hAngle⟩ := restore_angle Ω e p hComp hΩ gain P N hRaw
    A hA hAL hAP T hTe hTg hEnd
  refine ⟨B,hB,hBP,?_⟩
  have hModal : ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) =
      ((∑ i, ⌊-q false i / Real.pi⌋ : ℤ) : ℝ) - ((∑ i, ⌊-q true i / Real.pi⌋ : ℤ) : ℝ) := by
    rw [Finset.sum_sub_distrib]
    push_cast
    ring
  rw [hModal] at hIdx
  rw [hr true _ (hα true),hr false _ (hα false)] at hAngle
  rw [hk,hIdx]
  unfold modal
  linarith

end JainFirst.Unconditional.FixedContinuationChain
