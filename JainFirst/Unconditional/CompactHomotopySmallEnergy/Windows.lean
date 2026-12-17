module

public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Models

/-!
# Exact readings on every source ball

At length at most 3/2 two fixed source shifts suffice after using the
outer collars. At greater lengths the whole ball reads the forward
member, the reverse member or the scaled physical middle.
-/

@[expose] public noncomputable section

open Bundle Filter Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactHomotopySmallEnergy

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy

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

/-- The family, parameter and centre can change for the local estimate.
The original datum and its actual fixed lower label are held fixed. -/
def Reads (D : ContinuationData form) (L : Set M) (z : R2) (r : ℝ)
    (F : SmoothFamily form) : Prop :=
  ∃ a ∈ Icc (0 : ℝ) (3/2), ∃ (z' : R2) (s : ℝ), |z'.1| ≤ 5/4 ∧
    SourceReading D (F.data a) (fun _ ↦ L) (fun _ ↦ L) z z' s r

/-- A constant family suffices when a local reading has exact autonomous
tails at zero and one. -/
theorem reads_constant {D D' : ContinuationData form} {P Q : StripData form}
    (hN : D'.ExactOnStripData P (Iic 0)) (hP : D'.ExactOnStripData Q (Ici 1))
    {L : Set M} {z z' : R2} {s r : ℝ} (hr : r ≤ 1/4)
    (h : SourceReading D D' (fun _ ↦ L) (fun _ ↦ L) z z' s r) :
    Reads D L z r (SmoothFamily.constant D') := by
  obtain ⟨y,a,hy,hrd⟩ := exists_collar_source_reading D' (fun _ ↦ L)
    P Q L L 0 1 zero_le_one hN hP (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) z' hr
  have heq : (SmoothFamily.constant D').data 0 = D' :=
    data_eq_of_agreesAt (SmoothFamily.constant_agrees D' 0)
  refine ⟨0,⟨le_rfl,by norm_num⟩,y,a+s,?_,?_⟩
  · exact abs_le.2 ⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw [heq]
  exact h.trans hrd

/-- The compact neck interval uses two overlapping central source windows. -/
theorem short_reading {T : ℝ} (hT : T ∈ Icc (0 : ℝ) (3/2))
    (L : Set M) (z : R2) {r : ℝ} (hr : r ≤ 1/4) :
    Reads (selectedCompactRelativeData Qf Qr bf br T c) L z r
      (sourceShiftSmoothFamily (neckFamily Qf Qr bf br c) (-(1/2))) ∨
    Reads (selectedCompactRelativeData Qf Qr bf br T c) L z r
      (sourceShiftSmoothFamily (neckFamily Qf Qr bf br c) (3/2)) := by
  have h := selectedCompactRelativeData_ends Qf Qr bf br c hT.1
  obtain ⟨y,a,hy,hrd⟩ := exists_collar_source_reading _
    (fun _ ↦ L) A A L L (-T) (T+1) (by linarith [hT.1]) h.1 h.2
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) z hr
  have hshift (k : ℝ) (hk : |y.1-k| ≤ 5/4) :
      Reads (selectedCompactRelativeData Qf Qr bf br T c) L z r
        (sourceShiftSmoothFamily (neckFamily Qf Qr bf br c) k) := by
    have H := sourceShiftSmoothFamily_reading (neckFamily Qf Qr bf br c)
      (fun _ ↦ L) T k y r
    rw [neckFamily_data] at H
    exact ⟨T,hT,y-(k,0),k+a,hk,hrd.trans H⟩
  by_cases hs : y.1 ≤ 1/2
  · exact Or.inl (hshift _ (abs_le.2 ⟨by linarith [hy.1,hT.2],by linarith⟩))
  exact Or.inr (hshift _ (abs_le.2 ⟨by linarith,by linarith [hy.2,hT.2]⟩))

end JainFirst.Unconditional.CompactHomotopySmallEnergy
