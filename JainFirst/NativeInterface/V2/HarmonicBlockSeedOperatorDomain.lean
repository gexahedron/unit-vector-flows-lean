module

public import JainFirst.Floer.ConsecutiveBlockSeedInteriorSupport
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyAction

/-! A fixed compact interior window supports the actual Hamiltonian parameter
operator at every nearby normalized source. -/

public noncomputable section

open Filter Function Metric Set
open JainFirst.Floer

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {P Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n)
  (κ : ℕ → ℂ → P → Y →L[ℝ] (ℂ →L[ℝ] ℝ))

local notation "G" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n - 2) → ℝ)

/-- One compact interior support works for all arity seeds and all nearby marked sources. -/
theorem exists_harmonicBlockSeedOperatorDomain :
    ∃ ε > (0 : ℝ), ∃ K : Set ℂ,
      let U := ball (harmonicNormalizedSourceCenter hn d₀) ε
      U ⊆ (G).transportParameters ∧ IsCompact K ∧ K ⊆ openDisc ∧
      ∀ p ∈ U, ∀ z ∈ d₀.val.surface, z ∉ K → ∀ x : P, ∀ v : ℂ,
        blockSeedFamilyParameterCLM κ ((G).domain p) ((G).discTransport p z) x v = 0 := by
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp
    ((harmonicNormalizedSource_isOpen hn d₀).mem_nhds (harmonicNormalizedSource_center_mem hn d₀))
  let Q := closedBall (harmonicNormalizedSourceCenter hn d₀) (r/2)
  let U := ball (harmonicNormalizedSourceCenter hn d₀) (r/2)
  have hQ : Q ⊆ (G).transportParameters := (closedBall_subset_ball (half_lt_self hr)).trans hU
  have hUA : U ⊆ (G).transportParameters := ball_subset_closedBall.trans hQ
  obtain ⟨K,hK,hKD,hOff⟩ := exists_harmonicBlockSeed_compact_interior_support hn d₀ (isCompact_closedBall _ _) hQ
  have hz (p : B) (hp : p ∈ U) (z : ℂ) (hs : z ∈ d₀.val.surface) (hk : z ∉ K)
      (x : P) (v : ℂ) :
      blockSeedFamilyParameterCLM κ ((G).domain p) ((G).discTransport p z) x v = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    simp only [blockSeedFamilyParameterCLM_apply,blockSeedFamilyHamiltonian,
      hOff p (ball_subset_closedBall hp) z hs hk _ _ x,Finset.sum_const_zero,zero_apply]
  exact ⟨r/2,half_pos hr,K,hUA,hK,hKD,hz⟩

end JainFirst.NativeInterface.V2
