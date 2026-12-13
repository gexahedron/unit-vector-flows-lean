module

public import JainFirst.Unconditional.CompactRelativeLevels.Tail
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Application

/-! Extract the complete profile on a single subsequence. An extra centre
keeps its side relative to the two transitions and the coefficient limit,
including the case of a bounded centre between escaping transitions. -/

@[expose] public noncomputable section

open Bundle MeasureTheory Filter Function TopologicalSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeLevels

open CompactHomotopyEquationPassage MovingHomotopyLevels ContinuationCentralEquationPassage
  ContinuationEndWindowPassage Extraction.SmallEnergy EquationPassage

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy CompactHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 240000

open Floer.V4 StripCompactness NativeInterface.V2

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


variable {T : ℕ → ℝ} {L U : Set (Dart E → UnitSphere)}
  {x y : ℕ → C(ChordInterval,Dart E → UnitSphere)}
local notation "Datum" => (fun t ↦ selectedCompactRelativeData Qf Qr bf br t c)
local notation "Data" => (Datum ∘ T)

theorem autonomous_region {s : ℕ → ℝ} {i : Bool} (hr : Region T s i) :
    Canonical Qf Qr bf br c T s (ContinuationData.ofStripData (if i then B else A)) := by
  cases i
  · exact Or.inr (Or.inl ⟨hr,rfl⟩)
  obtain ⟨hl,hu⟩ : Tendsto (fun n ↦ s n + T n) atTop atTop ∧
      Tendsto (fun n ↦ s n - T n) atTop atBot := hr
  have ht : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun r ↦ ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (2*r)),
      hu.eventually (eventually_le_atBot 0)] with n hn hn'
    change 2*r ≤ s n + T n at hn
    change s n - T n ≤ 0 at hn'
    linarith
  exact Or.inr (Or.inr ⟨ht,Or.inr (Or.inr ⟨hl,hu,rfl⟩)⟩)

theorem keep_region {s : ℕ → ℝ} {i : Bool} (hr : Region T s i)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) : Region (T ∘ σ) (s ∘ σ) i := by
  cases i <;> simp only [Region, Bool.false_eq_true, ↓reduceIte] at hr ⊢
  · exact hr.imp (fun h ↦ h.comp hσ.tendsto_atTop) (fun h ↦ h.comp hσ.tendsto_atTop)
  exact ⟨hr.1.comp hσ.tendsto_atTop,hr.2.comp hσ.tendsto_atTop⟩

theorem keep_canonical {s : ℕ → ℝ} {D' : ContinuationData form}
    (h : Canonical Qf Qr bf br c T s D') {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Canonical Qf Qr bf br c (T ∘ σ) (s ∘ σ) D' := by
  have ht := hσ.tendsto_atTop
  rcases h with ⟨t,q,hT,hs,rfl⟩ | ⟨he,rfl⟩ | ⟨hT,h⟩
  · exact Or.inl ⟨t,q,hT.comp ht,hs.comp ht,rfl⟩
  · exact Or.inr (Or.inl ⟨he.imp (fun h ↦ h.comp ht) (fun h ↦ h.comp ht),rfl⟩)
  refine Or.inr (Or.inr ⟨hT.comp ht,?_⟩)
  rcases h with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ | ⟨hl,hr,rfl⟩
  · exact Or.inl ⟨q,hq.comp ht,rfl⟩
  · exact Or.inr (Or.inl ⟨q,hq.comp ht,rfl⟩)
  exact Or.inr (Or.inr ⟨hl.comp ht,hr.comp ht,rfl⟩)

theorem subprofile {d K : ℝ} (hP : AllPassages Qf Qr bf br c L U d)
    (hT : ∀ n, 0 ≤ T n) (u : ∀ n, ContinuationStrip (Data n) (fun _ ↦ L) (fun _ ↦ U) (x n) (y n)) (hK : ∀ n, (u n).energy ≤ K)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) {D' : ContinuationData form}
    (h : Canonical Qf Qr bf br c (T ∘ σ) s D') :
    ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : R2 → M), StrictMono τ ∧
      CoefficientLimit (Data ∘ σ ∘ τ) (s ∘ τ) D' ∧
      Profile (D := Data) (low := fun _ _ ↦ L) (x := x) (y := y) (U := U)
        u univ d K (σ ∘ τ) (s ∘ τ) D' (fun _ ↦ L) Z v := by
  obtain ⟨ρ,hρ,hR⟩ := canonical_reading Qf Qr bf br c (fun n ↦ hT (σ n)) h
  have h' := keep_canonical Qf Qr bf br c h hρ
  obtain ⟨τ,Z,v,hτ,hZ,hv,hj,hE,hl,hh⟩ :=
    hP (T ∘ σ ∘ ρ) (fun n ↦ hT (σ (ρ n)))
      (fun n ↦ u (σ (ρ n))) (s ∘ ρ) h' (fun n ↦ hK (σ (ρ n)))
  exact ⟨ρ ∘ τ,Z,v,hρ.comp hτ,hR.subseq hτ,hZ,fun _ _ ↦ mem_univ _,hv,hj,hE,hl,hh⟩

end JainFirst.Unconditional.CompactRelativeLevels
