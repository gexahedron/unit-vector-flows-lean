module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Directed
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Offsets

/-!
# The middle limit

Between the two directed windows the base datum is the middle strip.
For bounded shifts the perturbation amplitude tends to zero. For
escaping shifts the perturbation vanishes identically on every fixed
compact set from some point on.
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

theorem middle_windows
    (hl : Tendsto (fun n ↦ s n + T n) atTop atTop)
    (hr : Tendsto (fun n ↦ s n - T n) atTop atBot)
    {K : Set R2} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ z ∈ K, z.1+s n ∈ Icc (1-T n) (T n) := by
  obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨c₀,hc₀⟩ := (hK.image continuous_fst).bddBelow
  filter_upwards [hl.eventually (eventually_ge_atTop (1-c₀)),
    hr.eventually (eventually_le_atBot (-C))] with n hn hm z hz
  change 1-c₀ ≤ s n + T n at hn
  change s n - T n ≤ -C at hm
  have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
  have hzc : c₀ ≤ z.1 := hc₀ (mem_image_of_mem Prod.fst hz)
  exact ⟨by linarith, by linarith⟩

theorem middle_bounded (hT : Tendsto T atTop atTop)
    (hl : Tendsto (fun n ↦ s n + T n) atTop atTop)
    (hr : Tendsto (fun n ↦ s n - T n) atTop atBot)
    {q : ℝ} (hs : Tendsto s atTop (𝓝 q)) :
    CoefficientLimit D s (ContinuationData.ofStripData B) := by
  refine ⟨middleFamily Qf c,relativeScale ∘ T,s,0,q,tendsto_relativeScale_zero.comp hT,hs,?_,?_⟩
  · intro K hK
    filter_upwards [hT.eventually (eventually_ge_atTop 1), middle_windows hl hr hK]
      with n hn hm z hz
    rw [show z+(s n,0) = (z.1+s n,z.2) by ext <;> simp]
    exact middleFamily_agrees Qf Qr bf br c hn (hm z hz) z.2
  intro z
  rw [show z+(q,0) = (z.1+q,z.2) by ext <;> simp]
  constructor
  · intro x
    change (ContinuationData.ofStripData B).hamiltonian (z,x) =
      (ContinuationData.ofStripData B).hamiltonian ((z.1+q,z.2),x) -
        0 * Qf.family.perturbation c ((z.1+q,z.2),x)
    rw [zero_mul,sub_zero]
    rfl
  intro x
  refine Eq.trans ?_ ((SmoothFamily.constant_agrees (ContinuationData.ofStripData B)
    0 (z.1+q,z.2)).2 x).symm
  rw [ofStripData_structure,ofStripData_structure]

theorem middle_escaping (hT : Tendsto T atTop atTop)
    (hl : Tendsto (fun n ↦ s n + T n) atTop atTop)
    (hr : Tendsto (fun n ↦ s n - T n) atTop atBot)
    (hs : Tendsto s atTop atBot ∨ Tendsto s atTop atTop) :
    CoefficientLimit D s (ContinuationData.ofStripData B) := by
  rw [← translated_zero (ContinuationData.ofStripData B)]
  apply coefficient_limit_constant _ (b := fun _ ↦ 0) tendsto_const_nhds
  intro K hK
  have hoff : ∀ᶠ n in atTop, ∀ z ∈ K, z.1+s n ≤ 0 ∨ 1 ≤ z.1+s n := by
    rcases hs with h | h
    · obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddAbove
      filter_upwards [h.eventually (eventually_le_atBot (-C))] with n hn z hz
      have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
      exact Or.inl (by linarith)
    obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddBelow
    filter_upwards [h.eventually (eventually_ge_atTop (1-C))] with n hn z hz
    have hzC : C ≤ z.1 := hC (mem_image_of_mem Prod.fst hz)
    exact Or.inr (by linarith)
  filter_upwards [hT.eventually (eventually_ge_atTop 1),middle_windows hl hr hK,hoff]
    with n hn hm ho z hz
  simp only [Prod.mk_zero_zero,add_zero]
  rw [show z+(s n,0) = (z.1+s n,z.2) by ext <;> simp]
  exact (off_core Qf Qr bf br c _ (ho z hz)).trans
    (agreesAt_of_exact (selectedCompactRoundTrip_middle Qf Qr bf br hn) (hm z hz) z.1 z.2)

end JainFirst.Unconditional.CompactHomotopyEquationPassage
