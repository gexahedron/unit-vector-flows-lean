module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Finite

/-!
# The two directed windows

The relative perturbation is absent on either directed window.
Only the offset from its own centre survives in each limiting member.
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

theorem off_core {t : ℝ} (p : R2) (hp : p.1 ≤ 0 ∨ 1 ≤ p.1) :
    AgreesAt (selectedCompactRelativeData Qf Qr bf br t c)
      ((selectedCompactRoundTrip Qf Qr bf br).data t) p p := by
  apply relativeData_agreesAt_base
  rw [real_closure_sourceCore_eq]
  intro h
  rcases hp with hl | hr
  · linarith [h.1.1]
  · linarith [h.1.2]

theorem forward_limit (hT : Tendsto T atTop atTop)
    {q : ℝ} (hs : Tendsto (fun n ↦ s n + T n) atTop (𝓝 q)) :
    CoefficientLimit D s (translated (Qf.family.data bf) q) := by
  apply coefficient_limit_constant _ hs
  intro K hK
  obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddAbove
  filter_upwards [hT.eventually (eventually_ge_atTop 1),
    hT.eventually (eventually_ge_atTop (C+q+1)),
    hs.eventually (Iio_mem_nhds (show q < q+1 by linarith))] with n hn h₁ h₂ z hz
  have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
  change s n + T n < q+1 at h₂
  have h : z.1+s n ≤ 0 := by linarith
  rw [show z+(s n,0) = (z.1+s n,z.2) by ext <;> simp,
    show z+(s n + T n,0) = (z.1+s n+T n,z.2) by ext <;> simp [add_assoc]]
  exact (off_core Qf Qr bf br c _ (Or.inl h)).trans
    (selectedCompactRoundTrip_forward Qf Qr bf br hn (h.trans (by linarith)) z.2)

theorem reverse_limit (hT : Tendsto T atTop atTop)
    {q : ℝ} (hs : Tendsto (fun n ↦ s n - T n) atTop (𝓝 q)) :
    CoefficientLimit D s (translated (Qr.family.data br) q) := by
  apply coefficient_limit_constant _ hs
  intro K hK
  obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddBelow
  filter_upwards [hT.eventually (eventually_ge_atTop 1),
    hT.eventually (eventually_ge_atTop (2-C-q)),
    hs.eventually (Ioi_mem_nhds (show q-1 < q by linarith))] with n hn h₁ h₂ z hz
  have hzC : C ≤ z.1 := hC (mem_image_of_mem Prod.fst hz)
  change q-1 < s n - T n at h₂
  have h : 1 ≤ z.1+s n := by linarith
  rw [show z+(s n,0) = (z.1+s n,z.2) by ext <;> simp,
    show z+(s n - T n,0) = (z.1+s n-T n,z.2) by ext <;> simp [← add_sub_assoc]]
  exact (off_core Qf Qr bf br c _ (Or.inr h)).trans
    (selectedCompactRoundTrip_reverse Qf Qr bf br hn (by linarith) z.2)

end JainFirst.Unconditional.CompactHomotopyEquationPassage
