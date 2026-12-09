module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
public import TauCeti.Geometry.Manifold.Morse.Stable.SequentialCompactness
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCarrier
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-! The actual finite-phase Morse break of the top unary slot. -/

public noncomputable section

open Complex Filter Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryStrings HighUnary MiddleUnary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "F" => trineShearMorseFunction
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k
local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

theorem continuous_topSourcePhase : Continuous sourcePhase := by
  have hd : ∀ r : ℝ, r ^ 2 + 1 ≠ 0 := fun r ↦ (phaseDen_pos r).ne'
  have hRe : Continuous (fun r : ℝ ↦ (r ^ 2 - 1) / (r ^ 2 + 1)) :=
    ((continuous_id.pow 2).sub continuous_const).div ((continuous_id.pow 2).add continuous_const) hd
  have hIm : Continuous (fun r : ℝ ↦ (2 * r) / (r ^ 2 + 1)) :=
    (continuous_const.mul continuous_id).div ((continuous_id.pow 2).add continuous_const) hd
  apply continuous_induced_rng.2
  exact Complex.equivRealProdCLM.symm.continuous.comp (hRe.prodMk hIm)

theorem continuous_upperOrbit_output (i : Fin 3) : Continuous (fun s : ℝ ↦ (upperOrbit i s).eval 0) :=
  ((continuous_basedBoundary i (p 3)).comp continuous_topSourcePhase).congr
    (fun s ↦ (upperOrbit_output_phase i s).symm)

private def finiteBead (i : Fin 3) : String 3 2 0 where
  disc _ := upperOrbit i (axisA i)
  duration := Fin.elim0
  attachment j := j.elim0
  output := HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0)
    (Flow.mem_unstableSet.1 (upperOrbit_exception_unstable_two i))
  input := by
    rw [upperOrbit_exterior]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0) (critical_ray 3 atTop)

private theorem finiteBead_class (i : Fin 3) : (finiteBead i).relClass = trineDiagonalBasis i := by
  rw [String.relClass, Fin.sum_univ_one]
  exact upperOrbit_class _ _

/-- The bead at the excluded phase is the actual rigid upper pearl with its
original ordered marks and the degree-two backward ray. -/
def topFiniteBead (i : Fin 3) : RigidFibre 3 2 :=
  ⟨0, finiteBead i, by
    rw [String.expectedDimension_eq, finiteBead_class, trineRelativeMaslov_diagonalBasis]
    norm_num⟩

theorem topFiniteBead_class (i : Fin 3) : (topFiniteBead i).2.val.relClass = trineDiagonalBasis i :=
  finiteBead_class i

theorem topFiniteBead_disc (i : Fin 3) : (topFiniteBead i).2.val.disc 0 = upperOrbit i (axisA i) := by
  unfold topFiniteBead finiteBead
  rfl

private theorem neg_index (j : Fin 4) : manifoldMorseIndex 𝕀 (-F) (p j) + j.val = 3 := by
  have h := (trineShearMorseFunction_isMorse.isManifoldNondegenerateCriticalPoint_of_mfderiv_eq_zero
    (trineShearMorsePoint_critical j)).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  rw [trineShearMorsePoint_index] at h
  simpa using h

private theorem top_ne_two : (p 3) ≠ (p 2) := by
  intro h
  have he := congrArg F h
  rw [trineShearMorsePoint_value, trineShearMorsePoint_value] at he
  norm_num at he

abbrev TopMorseTail := trineAdaptiveField_adapted.morseTrajectorySlice (p 3) (p 2)

/-- The finite excluded phase has the actual broken limit. Both the
unshifted bead ray and the shifted complete Morse tail converge in the
compact-open topology for the same adapted field. -/
theorem topFiniteBreak_subseq (i : Fin 3) (w : ℕ → TopPhaseFibre i)
    (hw : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (axisA i))) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ) (a : TopMorseTail),
      StrictMono σ ∧ Tendsto τ atTop atBot ∧
      Tendsto (fun n ↦ AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ)) ((upperOrbit i (w (σ n)).val).eval 0))
        atTop (𝓝 (AdaptiveMinimum.adaptiveRay (Iic 0) ((upperOrbit i (axisA i)).eval 0))) ∧
      Tendsto (fun n ↦ AdaptiveMinimum.adaptiveRay (univ : Set ℝ)
        (Φ (τ n) ((upperOrbit i (w (σ n)).val).eval 0)))
        atTop (𝓝 (AdaptiveMinimum.adaptiveRay univ a.val)) := by
  let y n := (upperOrbit i (w n).val).eval 0
  let q := (upperOrbit i (axisA i)).eval 0
  have hlim : Tendsto y atTop (𝓝 q) := (continuous_upperOrbit_output i).continuousAt.tendsto.comp hw
  have h₂ := upperOrbit_exception_unstable_two i
  have h₃ n := (upperOrbit_output_unstable_top_iff i (w n).val).2 (w n).property
  let hX := trineAdaptiveField_adapted
  let hf := trineShearMorseFunction_isMorse
  let hRev := hX.neg hf
  have hUs (j : Fin 4) : (Φ).unstableSet (p j) = hRev.flow.stableSet (p j) :=
    hX.unstableSet_eq_stableSet_neg hf _
  rw [hUs] at h₂
  simp_rw [hUs] at h₃
  obtain ⟨k, x, z, s, σ, hσ, hx0, hxk, _, hxi, hz, hs, _, hshift⟩ :=
    (trineAdaptiveField_morseSmale.neg hf).exists_subseq_tendsto_broken_of_tendsto_mem_stableSet
      hf.neg h₂ hlim h₃
  have hk₀ : 0 < k := by
    by_contra nh
    obtain rfl : k = 0 := by omega
    exact top_ne_two (hxk.symm.trans hx0)
  have hk₁ : k ≤ 1 := by
    by_contra nh
    have hh : 1 < k := by omega
    let j : Fin (k + 1) := ⟨1, by omega⟩
    have hj₀ : (0 : Fin (k + 1)) < j := Nat.zero_lt_one
    have hjk : j < Fin.last k := hh
    have h₀ := hxi hj₀
    have hₖ := hxi hjk
    change manifoldMorseIndex 𝕀 (-F) (x j) < manifoldMorseIndex 𝕀 (-F) (x 0) at h₀
    change manifoldMorseIndex 𝕀 (-F) (x (Fin.last k)) < manifoldMorseIndex 𝕀 (-F) (x j) at hₖ
    rw [hx0] at h₀
    rw [hxk] at hₖ
    have hIdx := neg_index 2
    change manifoldMorseIndex 𝕀 (-F) (p 2) + 2 = 3 at hIdx
    omega
  obtain rfl : k = 1 := by omega
  have hz₀ := hz 0
  have hs₀ := hs 0
  have hsh := hshift 0
  change z 0 ∈ hRev.flow.unstableSet (x 0) ∩ hRev.flow.stableSet (x (Fin.last 1)) at hz₀
  have hflow : hRev.flow = (Φ).reverse := hX.neg_flow hf
  rw [hx0, hxk, hflow, Flow.unstableSet_reverse, Flow.stableSet_reverse] at hz₀
  have hj : z 0 ∈ (Φ).unstableSet (p 3) ∩ (Φ).stableSet (p 2) := ⟨hz₀.2, hz₀.1⟩
  obtain ⟨t, ht, _⟩ := hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet top_ne_two hj
  let a : TopMorseTail := ⟨Φ t (z 0), hX.mem_morseTrajectorySlice.2
    ⟨(Flow.apply_mem_unstableSet_iff Φ t).2 hj.1, (Flow.apply_mem_stableSet_iff Φ t).2 hj.2, ht⟩⟩
  let τ n := -(s 0 n) + t
  have hτ : Tendsto τ atTop atBot := by
    apply Filter.tendsto_atBot.2
    intro c
    filter_upwards [Filter.tendsto_atTop.1 hs₀ (t - c)] with n hn
    change -(s 0 n) + t ≤ c
    linarith
  refine ⟨σ, τ, a, hσ, hτ, ?_, ?_⟩
  · exact (AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ))).continuous.continuousAt.tendsto.comp
      (hlim.comp hσ.tendsto_atTop)
  · apply (AdaptiveMinimum.adaptiveRay (univ : Set ℝ)).continuous.continuousAt.tendsto.comp
    change Tendsto (fun n ↦ hRev.flow (s 0 n) (y (σ n))) atTop (𝓝 (z 0)) at hsh
    rw [hflow] at hsh
    refine (((Φ).continuous_toFun t).continuousAt.tendsto.comp hsh).congr fun n ↦ ?_
    change Φ t (Φ (-(s 0 n)) (y (σ n))) = Φ (τ n) (y (σ n))
    rw [← Flow.map_add, add_comm]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
