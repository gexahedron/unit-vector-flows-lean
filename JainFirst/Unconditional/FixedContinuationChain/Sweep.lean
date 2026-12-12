module

public import JainFirst.Unconditional.FixedContinuationChain.Reading
public import JainFirst.Unconditional.FixedContinuationChain.FrameChange

/-! The angle swept in restoring the physical planes depends only on
the common end. Its sign is always lower minus upper. -/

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

namespace EndReading

def orbit (T : EndReading D n) (b : Bool) (t : I) : V ≃L[ℝ] V :=
  measuredRealGauge T.coords
    (continuationIndexFibreShearEquiv ((t : ℝ) * ((edge b : ℝ)*T.gain)))

def Sweeps (T : EndReading D n) (α : ℝ) : Prop :=
  ∃ (B : Bool → I → CF) (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V)),
    (∀ b t, (RealV).map ((B b t).toLinearMap.restrictScalars ℝ) =
      (T.plane b).map (T.orbit b t).toLinearMap) ∧ complexBoundaryAngle B hB = α

theorem Related.sweep_eq {T S : EndReading D n} (h : T.Related S)
    {α β : ℝ} (ht : T.Sweeps α) (hs : S.Sweeps β) : α = β := by
  obtain ⟨A,hA,hAt,rfl⟩ := ht
  obtain ⟨B,hB,hBs,rfl⟩ := hs
  obtain ⟨he,W,C,hC,hW,hP⟩ := h
  let J := stripUnitaryComplexFrame W
  have hc (b : Bool) (t : I) (z : V) :
      J (T.orbit b t z) = S.orbit b t (J z) := by
    unfold orbit
    rw [he]
    exact measuredRealGauge_common_comparison T.coords S.coords (J.restrictScalars ℝ) C
      (continuationIndexFibreShearEquiv ((t : ℝ) * ((edge b : ℝ)*S.gain))) hW
      (hC ((t : ℝ) * ((edge b : ℝ)*S.gain))) z
  apply angle_of_common_change A B hA hB J
  intro b t
  rw [hAt,hBs,← hP b,← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (hc b t)

theorem common_sweep {X : Type} (P : X → EndReading D n → Prop)
    (h : ∀ x T S, P x T → P x S → T.Related S) :
    ∃ r : X → ℝ, ∀ x T α, P x T → T.Sweeps α → α = r x := by
  have he (x : X) : ∃ r : ℝ, ∀ T α, P x T → T.Sweeps α → α = r := by
    by_cases hn : ∃ T α, P x T ∧ T.Sweeps α
    · obtain ⟨T,α,ht,ha⟩ := hn
      exact ⟨α,fun S _ hs hb ↦ (h x S T hs ht).sweep_eq hb ha⟩
    exact ⟨0,fun S β hs hb ↦ False.elim (hn ⟨S,β,hs,hb⟩)⟩
  choose r hr using he
  exact ⟨r,hr⟩

end EndReading

end JainFirst.Unconditional.FixedContinuationChain
