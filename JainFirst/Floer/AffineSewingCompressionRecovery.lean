module

public import JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineSewingCompression

/-! Positive raw parameters recovering a corner eventually lie in the compressed chart image. -/

public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.NativeInterface.V2

variable {n b : ℕ}

/-- A family of compression fractions may vary with the bodies. Convergence
to positive fractions at the fixed corner suffices for eventual recovery. -/
theorem eventually_recoverAffineSewingParameters
    (a : ℕ → Fin n → ℝ) (a₀ : Fin n → ℝ) (ha : ∀ i, a₀ i ∈ Ioo 0 1)
    (haLim : ∀ i, Tendsto (fun k ↦ a k i) atTop (𝓝 (a₀ i)))
    (q : ℕ → SewingParameters n b) (body : Fin b → ℝ)
    (hqLim : Tendsto q atTop (𝓝 (0,body))) (hqPos : ∀ᶠ k in atTop, SewingPositive (q k)) :
    ∀ᶠ k in atTop, q k ∈ compressedAffinePositiveRange (a k) b ∧
      SewingPositive (recoverAffineSewingParameters (a k) (q k)) ∧
        compressAffineSewingParameters (a k) (recoverAffineSewingParameters (a k) (q k)) = q k := by
  have haIn : ∀ᶠ k in atTop, ∀ i, a k i ∈ Ioo 0 1 := by
    rw [Filter.eventually_all]
    intro i
    exact (haLim i).eventually_mem (Ioo_mem_nhds (ha i).1 (ha i).2)
  have hqIn : ∀ᶠ k in atTop, ∀ i, 1 - a k i < Real.exp (-((q k).1 i)) := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun w : SewingParameters n b ↦ w.1 i) := (continuous_apply i).comp continuous_fst
    have hS : Tendsto (fun k ↦ (q k).1 i) atTop (𝓝 (0 : ℝ)) := hc.continuousAt.tendsto.comp hqLim
    have hE : Tendsto (fun k ↦ Real.exp (-((q k).1 i))) atTop (𝓝 (1 : ℝ)) := by
      have heq : (Real.exp ∘ fun k ↦ -((q k).1 i)) = (fun k ↦ Real.exp (-((q k).1 i))) := rfl
      simpa only [heq, neg_zero, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hS.neg
    exact (tendsto_const_nhds.sub (haLim i)).eventually_lt hE (sub_lt_self _ (ha i).1)
  filter_upwards [haIn,hqIn,hqPos] with k hkA hkR hkP
  have hk : q k ∈ compressedAffinePositiveRange (a k) b := ⟨hkP,hkR⟩
  exact ⟨hk,recoverAffineSewingParameters_mapsTo (a k) hkA hk,
    compress_recoverAffineSewingParameters (a k) hkA hk⟩

end JainFirst.NativeInterface.V2
