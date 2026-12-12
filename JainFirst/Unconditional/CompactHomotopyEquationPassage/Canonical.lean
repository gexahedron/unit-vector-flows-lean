module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Middle

/-!
# Canonical coefficient limits of the selected compact homotopy

The first clock is the source shift relative to the entering window
at −T and the second is relative to the returning window at T. The
middle case imposes no extra convergence condition on the shift.
-/

@[expose] public noncomputable section

open Bundle Filter Function TopologicalSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy CompactHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)


variable {T s : ℕ → ℝ}

local notation "D" => (fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)

/-- The limit equations indexed by their actual positions. -/
def Canonical (T s : ℕ → ℝ) (D' : ContinuationData form) : Prop :=
  (∃ t q, Tendsto T atTop (𝓝 t) ∧ Tendsto s atTop (𝓝 q) ∧
    D' = translated (selectedCompactRelativeData Qf Qr bf br t c) q) ∨
  ((Tendsto (fun n ↦ s n + T n) atTop atBot ∨ Tendsto (fun n ↦ s n - T n) atTop atTop) ∧
    D' = ContinuationData.ofStripData A) ∨
  (Tendsto T atTop atTop ∧
    ((∃ q, Tendsto (fun n ↦ s n + T n) atTop (𝓝 q) ∧ D' = translated (Qf.family.data bf) q) ∨
     (∃ q, Tendsto (fun n ↦ s n - T n) atTop (𝓝 q) ∧ D' = translated (Qr.family.data br) q) ∨
     (Tendsto (fun n ↦ s n + T n) atTop atTop ∧ Tendsto (fun n ↦ s n - T n) atTop atBot ∧
        D' = ContinuationData.ofStripData B)))

theorem canonical_reading (hT : ∀ n, 0 ≤ T n) {D' : ContinuationData form}
    (h : Canonical Qf Qr bf br c T s D') :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ CoefficientLimit (D ∘ σ) (s ∘ σ) D' := by
  rcases h with ⟨t,q,ht,hs,rfl⟩ | ⟨he,rfl⟩ | ⟨ht,h⟩
  · exact ⟨id,strictMono_id,finite_limit Qf Qr bf br c ht hs⟩
  · exact ⟨id,strictMono_id,exterior_limit Qf Qr bf br c hT he⟩
  rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ | ⟨hl,hr,rfl⟩
  · exact ⟨id,strictMono_id,forward_limit Qf Qr bf br c ht hq⟩
  · exact ⟨id,strictMono_id,reverse_limit Qf Qr bf br c ht hq⟩
  obtain ⟨σ,hσ,hs⟩ := offset_subsequence s
  refine ⟨σ,hσ,?_⟩
  have ht' := ht.comp hσ.tendsto_atTop
  have hl' : Tendsto (fun n ↦ (s ∘ σ) n + (T ∘ σ) n) atTop atTop := hl.comp hσ.tendsto_atTop
  have hr' : Tendsto (fun n ↦ (s ∘ σ) n - (T ∘ σ) n) atTop atBot := hr.comp hσ.tendsto_atTop
  rcases hs with hs | ⟨q,hs⟩ | hs
  · exact middle_escaping Qf Qr bf br c ht' hl' hr' (Or.inl hs)
  · exact middle_bounded Qf Qr bf br c ht' hl' hr' hs
  exact middle_escaping Qf Qr bf br c ht' hl' hr' (Or.inr hs)

end JainFirst.Unconditional.CompactHomotopyEquationPassage
