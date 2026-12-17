module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Graph

/-!
# Finite necks and the exterior of a compact comparison

A convergent shift remains a source translation in the limiting
equation. Both exterior rays carry the original based strip datum.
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

theorem finite_limit {t q : ℝ} (hT : Tendsto T atTop (𝓝 t)) (hs : Tendsto s atTop (𝓝 q)) :
    CoefficientLimit D s (translated (selectedCompactRelativeData Qf Qr bf br t c) q) := by
  refine ⟨neckFamily Qf Qr bf br c,T,s,t,q,hT,hs,?_,?_⟩
  · intro K _
    exact Eventually.of_forall fun n z _ ↦ by
      rw [neckFamily_data]
      exact AgreesAt.refl _ _
  intro z
  rw [neckFamily_data]
  exact translated_agrees _ _ _

theorem exterior_limit (hT : ∀ n, 0 ≤ T n)
    (hs : Tendsto (fun n ↦ s n + T n) atTop atBot ∨ Tendsto (fun n ↦ s n - T n) atTop atTop) :
    CoefficientLimit D s (ContinuationData.ofStripData A) := by
  rw [← translated_zero (ContinuationData.ofStripData A)]
  apply coefficient_limit_constant _ (b := fun _ ↦ 0) tendsto_const_nhds
  intro K hK
  rcases hs with hl | hr
  · obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddAbove
    filter_upwards [hl.eventually (eventually_le_atBot (-C))] with n hn z hz
    have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
    change s n + T n ≤ -C at hn
    simp only [Prod.mk_zero_zero,add_zero]
    rw [show z+(s n,0) = (z.1+s n,z.2) by ext <;> simp]
    exact agreesAt_of_exact (selectedCompactRelativeData_ends Qf Qr bf br c (hT n)).1
      (s := z.1+s n) (by rw [mem_Iic]; linarith) z.1 z.2
  obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddBelow
  filter_upwards [hr.eventually (eventually_ge_atTop (1-C))] with n hn z hz
  have hzC : C ≤ z.1 := hC (mem_image_of_mem Prod.fst hz)
  change 1-C ≤ s n - T n at hn
  simp only [Prod.mk_zero_zero,add_zero]
  rw [show z+(s n,0) = (z.1+s n,z.2) by ext <;> simp]
  exact agreesAt_of_exact (selectedCompactRelativeData_ends Qf Qr bf br c (hT n)).2
    (s := z.1+s n) (by rw [mem_Ici]; linarith) z.1 z.2

end JainFirst.Unconditional.CompactHomotopyEquationPassage
