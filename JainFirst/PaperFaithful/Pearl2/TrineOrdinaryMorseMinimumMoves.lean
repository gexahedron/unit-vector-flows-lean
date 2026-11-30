module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinarySphereMorseExclusion
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.Floer.V5.Cards.Morse3Projective
import JainFirst.PaperFaithful.Pearl2.MorseTransport
import TauCeti.Topology.Algebra.Projectivization

/-! Three actual nearby Morse models with distinct physical minima and
the open avoidance condition that excludes a sphere-only binary limit. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

local notation "V" => (Fin 4 → ℝ)
local notation "RP3" => ℙ ℝ V

theorem model_isMorse (d : ProjectiveDiffeomorph) :
    IsMorse 𝓘(ℝ, Fin 3 → ℝ) (cupInputFunction d) :=
  isMorse_comp_models (isMorse_comp_models rp3_isMorse d) trineShearCoordinates

theorem model_isMorseSmale (d : ProjectiveDiffeomorph) :
    (cupInputField_adapted d).IsMorseSmale :=
  morseSmale_mpullback (Cup.inputField_adapted d)
    (morseSmale_mpullback rp3SymmetricField_adapted rp3SymmetricField_isMorseSmale d)
    trineShearCoordinates

/-- The exact Morse count of each transported field is zero. -/
theorem model_morseBoundary_zero (d : ProjectiveDiffeomorph) :
    (model_isMorseSmale d).morseBoundary (model_isMorse d) = 0 := by
  have hzero := morseBoundary_pullback_zero rp3SymmetricField_adapted d
    rp3_isMorse rp3SymmetricField_isMorseSmale rp3SymmetricField_morseBoundary_zero
  exact morseBoundary_pullback_zero (Cup.inputField_adapted d) trineShearCoordinates
    (isMorse_comp_models rp3_isMorse d) _ hzero

private def moveVector (t : ℝ) (v : V) : V :=
  ![v 0 - t * (v 0 + v 1), v 1 + t * (v 0 + v 1), v 2, v 3]

private def moveLinear (t : ℝ) : V ≃ₗ[ℝ] V where
  toFun := moveVector t
  invFun := moveVector (-t)
  left_inv v := by ext j; fin_cases j <;> simp [moveVector]
  right_inv v := by ext j; fin_cases j <;> simp [moveVector] <;> ring
  map_add' v w := by ext j; fin_cases j <;> simp [moveVector] <;> ring
  map_smul' a v := by
    ext j
    fin_cases j
    all_goals simp [moveVector]
    all_goals ring

/-- A smooth projective coordinate change. Pulling back the actual field by
this change moves its minimum and changes the defining first coordinate. -/
def minimumMove (t : ℝ) : ProjectiveDiffeomorph :=
  mapDiffeomorph (moveLinear t) ∞

theorem minimumMove_zero (q : RP3) : minimumMove 0 q = q := by
  have he : moveLinear 0 = LinearEquiv.refl ℝ V := by
    ext v j
    fin_cases j <;> simp [moveLinear, moveVector]
  rw [minimumMove, he, coe_mapDiffeomorph]
  exact congrFun map_id q

theorem minimumMove_symm (t : ℝ) : (minimumMove t).symm = minimumMove (-t) := by
  rw [minimumMove, mapDiffeomorph_symm, minimumMove]
  congr 1
  ext v j
  rfl

private theorem minimumMove_eq_linearProjection (t : ℝ) (q : RP3) :
    minimumMove t q = linearProjection (moveLinear t).toLinearMap q := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [minimumMove, coe_mapDiffeomorph, map_mk,
      linearProjection_mk _ hv ((map_ne_zero_iff _ (moveLinear t).injective).2 hv)]

/-- Joint continuity belongs to the actual projective map, including all
projective charts. Thus the small parameter witnesses actual proximity. -/
theorem continuous_minimumMove : Continuous (fun q : ℝ × RP3 ↦ minimumMove q.1 q.2) := by
  simp only [minimumMove_eq_linearProjection]
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, p⟩
  refine continuousAt_linearProjection (G := fun t : ℝ ↦ (moveLinear t).toLinearMap)
    (t₀ := t) (y₀ := p) ?_ ?_
  · apply continuous_pi
    intro j
    change Continuous (fun q : ℝ × V ↦ moveVector q.1 q.2 j)
    fin_cases j <;> simp [moveVector] <;> fun_prop
  · exact (mem_linearProjectionDomain_iff _).2
      ((map_ne_zero_iff _ (moveLinear t).injective).2 p.rep_ne_zero)

theorem continuous_minimumMove_inverse :
    Continuous (fun q : ℝ × RP3 ↦ (minimumMove q.1).symm q.2) := by
  simp only [minimumMove_symm]
  exact continuous_minimumMove.comp (continuous_fst.neg.prodMk continuous_snd)

private theorem coordinate_one_of_moved_minimum (s t : ℝ) :
    minimumMove s ((minimumMove t).symm (coordinateLine 0)) ∈ affineOpen (1 : Fin 4) ↔
      s ≠ t := by
  rw [minimumMove_symm]
  simp only [minimumMove, coordinateLine, coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff]
  change (moveVector s (moveVector (-t) (Pi.single (0 : Fin 4) 1))) 1 ≠ 0 ↔ s ≠ t
  have he : (moveVector s (moveVector (-t) (Pi.single (0 : Fin 4) 1))) 1 = s - t := by
    norm_num [moveVector, Pi.single_apply]
    ring
  rw [he, sub_ne_zero]

/-- The actual transported minima are distinct for distinct real parameters. -/
theorem minimumMove_point_injective : Injective (fun t ↦ cupInputPoint (minimumMove t) 0) := by
  intro s t h
  by_contra hst
  have he := congrArg (fun q ↦ minimumMove s (trineShearCoordinates q)) h
  simp only [cupInputPoint, trineShearCoordinates.apply_symm_apply,
    Diffeomorph.apply_symm_apply] at he
  have hf := (coordinate_one_of_moved_minimum s t).2 hst
  rw [← he] at hf
  simp [coordinateLine, mk_mem_affineOpen_iff] at hf

/-- A simultaneous set of three actual transports, each approaching the
identity as the common scale tends to zero. -/
def nearbyModels (t : ℝ) (a : Fin 3) : ProjectiveDiffeomorph :=
  minimumMove ((a.val : ℝ) * t)

theorem eventually_nearbyModels_commonMinimumBasins :
    ∀ᶠ t in 𝓝 (0 : ℝ), CommonMinimumBasins (nearbyModels t) := by
  apply eventually_commonMinimumBasins nearbyModels
  · intro a
    change Continuous (fun q : ℝ × RP3 ↦ minimumMove ((a.val : ℝ) * q.1) q.2)
    exact continuous_minimumMove.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  · intro a
    change Continuous (fun q : ℝ × RP3 ↦ (minimumMove ((a.val : ℝ) * q.1)).symm q.2)
    exact continuous_minimumMove_inverse.comp
      ((continuous_const.mul continuous_fst).prodMk continuous_snd)
  · intro a q
    simpa [nearbyModels] using minimumMove_zero q

theorem nearbyModels_minima_injective {t : ℝ} (ht : t ≠ 0) :
    Injective (fun a ↦ cupInputPoint (nearbyModels t a) 0) := by
  intro a b h
  have he := minimumMove_point_injective h
  have hab : (a.val : ℝ) = b.val := mul_right_cancel₀ ht he
  exact Fin.ext (by exact_mod_cast hab)

/-- The independently positioned minima can be chosen simultaneously at
arbitrarily small positive scale. -/
theorem exists_nearbyModels_commonMinimumBasins (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo (0 : ℝ) ε, CommonMinimumBasins (nearbyModels t) ∧
      Injective (fun a ↦ cupInputPoint (nearbyModels t a) 0) := by
  obtain ⟨ρ, hρ, hB⟩ := Metric.mem_nhds_iff.1 eventually_nearbyModels_commonMinimumBasins
  let t := min ρ ε / 2
  have ht : 0 < t := div_pos (lt_min hρ hε) zero_lt_two
  have htρ : t < ρ := lt_of_lt_of_le (half_lt_self (lt_min hρ hε)) (min_le_left _ _)
  have htε : t < ε := lt_of_lt_of_le (half_lt_self (lt_min hρ hε)) (min_le_right _ _)
  refine ⟨t, ⟨ht, htε⟩, hB ?_, nearbyModels_minima_injective ht.ne'⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htρ

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
