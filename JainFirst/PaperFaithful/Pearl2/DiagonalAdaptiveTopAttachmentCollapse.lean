module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentLength
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! Distinct physical endpoints cannot collapse to one point on a length-zero connector. -/

public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

/-- A family of physical connectors with these endpoints has no
continuous extension at the common collapsed length-zero corner. -/
theorem topAttachment_no_continuous_zero_neck
    (f : ℝ × ℝ → TrineLevel) (hf : ContinuousAt f (0, 0))
    (hleft : ∀ L : ℝ, 0 < L → f (L, 0) = p₃)
    (hright : ∀ L : ℝ, 0 < L → f (L, L) = p₀) : False := by
  have hL : Tendsto (fun L : ℝ ↦ L) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousWithinAt
  have he : ∀ᶠ L : ℝ in 𝓝[>] (0 : ℝ), 0 < L := self_mem_nhdsWithin
  have h₃ : Tendsto (fun L : ℝ ↦ f (L, 0)) (𝓝[>] (0 : ℝ)) (𝓝 p₃) :=
    tendsto_const_nhds.congr' (he.mono fun L h ↦ (hleft L h).symm)
  have h₀ : Tendsto (fun L : ℝ ↦ f (L, L)) (𝓝[>] (0 : ℝ)) (𝓝 p₀) :=
    tendsto_const_nhds.congr' (he.mono fun L h ↦ (hright L h).symm)
  have a : f (0, 0) = p₃ := tendsto_nhds_unique
    (hf.tendsto.comp (hL.prodMk_nhds tendsto_const_nhds)) h₃
  have b : f (0, 0) = p₀ := tendsto_nhds_unique
    (hf.tendsto.comp (hL.prodMk_nhds hL)) h₀
  have h := congrArg trineShearMorseFunction (a.symm.trans b)
  rw [trineShearMorsePoint_value, trineShearMorsePoint_value] at h
  norm_num at h

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
