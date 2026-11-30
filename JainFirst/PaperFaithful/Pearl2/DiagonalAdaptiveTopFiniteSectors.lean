module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopFiniteBreak
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlowCoordinates
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase

/-! The two physical finite approach sectors select the two actual Morse tails. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open HighUnary MiddleUnary MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p" k => trineShearMorsePoint k
local notation "e" => trineShearCoordinates

/-- The ratio of the last two homogeneous coordinates in the degree-two chart. -/
def topTailCoordinate (q : TrineLevel) : ℝ := affineChart (2 : Fin 4) (e q) (2 : Fin 3)

private theorem continuousAt_topTailCoordinate {q : TrineLevel} (h : e q ∈ affineOpen 2) :
    ContinuousAt topTailCoordinate q := by
  apply (continuous_apply (2 : Fin 3)).continuousAt.comp
  exact ((continuousOn_affineChart (2 : Fin 4)).continuousAt ((isOpen_affineOpen _).mem_nhds h)).comp
    ((e).continuous.continuousAt)

private theorem topTailCoordinate_ne_zero {q : TrineLevel}
    (h₂ : e q ∈ affineOpen 2) (h₃ : e q ∈ affineOpen 3) : topTailCoordinate q ≠ 0 := by
  unfold topTailCoordinate
  generalize hq : e q = x at h₂ h₃ ⊢
  clear hq q
  induction x using Projectivization.ind with
  | h v hv =>
    rw [mk_mem_affineOpen_iff] at h₂ h₃
    rw [affineChart_mk]
    exact div_ne_zero h₃ h₂

private theorem affine_mem_flow (k : Fin 4) {q : TrineLevel} (h : e q ∈ affineOpen k) (t : ℝ) :
    e (Φ t q) ∈ affineOpen k := by
  rw [← trineAdaptiveFlow_coordinates]
  exact (adaptiveFlow_affineOpen k _ t).2 h

private theorem topTailCoordinate_negative_flow {q : TrineLevel}
    (h₂ : e q ∈ affineOpen 2) (h₃ : e q ∈ affineOpen 3) (t : ℝ) :
    topTailCoordinate (Φ t q) < 0 ↔ topTailCoordinate q < 0 := by
  let g (s : ℝ) := topTailCoordinate (Φ s q)
  have hn (s : ℝ) : g s ≠ 0 := topTailCoordinate_ne_zero (affine_mem_flow 2 h₂ s) (affine_mem_flow 3 h₃ s)
  have hf : Continuous (fun s : ℝ ↦ Φ s q) := (Φ).continuous continuous_id continuous_const
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.2
    intro s
    change ContinuousAt (topTailCoordinate ∘ fun t : ℝ ↦ Φ t q) s
    exact ContinuousAt.comp (f := fun t : ℝ ↦ Φ t q) (x := s)
      (continuousAt_topTailCoordinate (affine_mem_flow 2 h₂ s)) (hf.continuousAt (x := s))
  have hOpposite {a b : ℝ} (ha : g a ≤ 0) (hb : 0 ≤ g b) : False := by
    have hmid : (0 : ℝ) ∈ uIcc (g a) (g b) := by
      rw [uIcc_of_le (ha.trans hb)]
      exact ⟨ha, hb⟩
    obtain ⟨s, _, h⟩ := intermediate_value_uIcc hc.continuousOn hmid
    exact hn s h
  have hg : g 0 = topTailCoordinate q := by simp only [g, Flow.map_zero_apply]
  rw [← hg]
  change g t < 0 ↔ g 0 < 0
  exact ⟨fun h ↦ lt_of_not_ge (fun hn ↦ hOpposite h.le hn),
    fun h ↦ lt_of_not_ge (fun hn ↦ hOpposite h.le hn)⟩

private theorem topTail_affine (a : TopMorseTail) : e a.val ∈ affineOpen 2 ∧ e a.val ∈ affineOpen 3 := by
  obtain ⟨hu, hs, _⟩ := trineAdaptiveField_adapted.mem_morseTrajectorySlice.1 a.property
  rw [trineAdaptive_same_unstable, TopUnary.trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff] at hu
  rw [trineAdaptive_same_stable, FirstUnaryBreaks.stable_iff_projective, rp3SymmetricField_mem_stableSet_iff] at hs
  exact ⟨hs.1, hu.1⟩

private def topTailOfSign (negative : Bool) : TopMorseTail := by
  let q := rp3AdjacentPoint 2 negative
  have hq := rp3SymmetricField_adapted.mem_morseTrajectorySlice.1 (rp3AdjacentPoint_mem_slice 2 negative)
  refine ⟨(e).symm q, trineAdaptiveField_adapted.mem_morseTrajectorySlice.2 ⟨?_, ?_, ?_⟩⟩
  · rw [trineAdaptive_same_unstable, TopUnary.trine_unstable_iff, Diffeomorph.apply_symm_apply]
    exact hq.1
  · rw [trineAdaptive_same_stable, FirstUnaryBreaks.stable_iff_projective]
    change e ((e).symm q) ∈ _
    rw [Diffeomorph.apply_symm_apply]
    exact hq.2.1
  · change rp3Function (e ((e).symm q)) = _
    rw [Diffeomorph.apply_symm_apply, trineShearMorsePoint_value, trineShearMorsePoint_value]
    rw [show q = rp3AdjacentPoint 2 negative from rfl, rp3Function_adjacentPoint]
    norm_num

private theorem topTailOfSign_coordinate (negative : Bool) :
    topTailCoordinate (topTailOfSign negative).val = if negative then -1 else 1 := by
  unfold topTailCoordinate topTailOfSign
  rw [Diffeomorph.apply_symm_apply, rp3AdjacentPoint, affineChart_mk]
  change rp3AdjacentVector 2 negative 3 / rp3AdjacentVector 2 negative 2 = _
  cases negative <;> norm_num [rp3AdjacentVector, Pi.single_apply]

private theorem topTailOfSign_negative (negative : Bool) :
    topTailCoordinate (topTailOfSign negative).val < 0 ↔ negative = true := by
  rw [topTailOfSign_coordinate]
  cases negative <;> norm_num

/-- The two explicitly realized homogeneous signs are exactly the true midpoint tails. -/
def topMorseTailEquivSigns : Bool ≃ TopMorseTail := by
  have hi : Injective topTailOfSign := by
    intro a b h
    have hs := (topTailOfSign_negative a).symm.trans (h ▸ topTailOfSign_negative b)
    cases a <;> cases b <;> simp_all
  let E : TopMorseTail ≃ Bool := ((pureUnaryEquivSlice 2 3 rfl).symm.trans
    (pureUnaryEquivLegacy 2 3 rfl)).trans (unaryEquivBool 2 3 rfl)
  have he := Finite.surjective_of_injective (E.injective.comp hi)
  exact Equiv.ofBijective topTailOfSign ⟨hi, fun a ↦ by
    obtain ⟨b, hb⟩ := he (E a)
    exact ⟨b, E.injective hb⟩⟩

private theorem topSourceCoordinate (i : Fin 3) (s : ℝ) :
    topTailCoordinate ((upperOrbit i s).eval 0) = (s - axisA i) / axisB i := by
  rw [topTailCoordinate, upperOrbit_interior, upperPoint, affineChart_mk, upperVector_coords]
  rfl

private theorem topSource_affine (i : Fin 3) (s : TopPhaseFibre i) :
    e ((upperOrbit i s.val).eval 0) ∈ affineOpen 2 ∧ e ((upperOrbit i s.val).eval 0) ∈ affineOpen 3 := by
  rw [upperOrbit_interior, upperPoint, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff, upperVector_coords]
  exact ⟨axisB_ne_zero i, sub_ne_zero.mpr s.property⟩

private def finiteNegativeSign (i : Fin 3) (above : Bool) : Bool :=
  decide (if above then axisB i < 0 else 0 < axisB i)

private theorem finiteNegativeSign_iff (i : Fin 3) (s : ℝ) (above : Bool)
    (h : if above then axisA i < s else s < axisA i) :
    topTailCoordinate ((upperOrbit i s).eval 0) < 0 ↔ finiteNegativeSign i above = true := by
  rw [topSourceCoordinate, finiteNegativeSign, decide_eq_true_iff, div_neg_iff]
  cases above
  · have h₁ : s - axisA i < 0 := sub_neg.mpr h
    exact ⟨fun he ↦ (he.resolve_left fun hh ↦ (not_lt_of_gt h₁) hh.1).2,
      fun he ↦ Or.inr ⟨h₁, he⟩⟩
  · have h₁ : 0 < s - axisA i := sub_pos.mpr h
    exact ⟨fun he ↦ (he.resolve_right fun hh ↦ (not_lt_of_gt h₁) hh.1).2,
      fun he ↦ Or.inl ⟨h₁, he⟩⟩

/-- The actual finite breakpoint tail selected by a side of the real phase. -/
def topFiniteSectorTail (i : Fin 3) (above : Bool) : TopMorseTail :=
  topMorseTailEquivSigns (finiteNegativeSign i above)

theorem topFiniteSectorTail_ne (i : Fin 3) : topFiniteSectorTail i false ≠ topFiniteSectorTail i true := by
  intro h
  have he := topMorseTailEquivSigns.injective h
  rcases lt_or_gt_of_ne (axisB_ne_zero i) with hn | hp
  · simp [finiteNegativeSign, hn, not_lt_of_gt hn] at he
  · simp [finiteNegativeSign, hp, not_lt_of_gt hp] at he

/-- The actual shifted complete ray approaches the prescribed tail of
its physical phase sector. Both sectors thus reach different broken rays. -/
theorem topFiniteBreak_sector_subseq (i : Fin 3) (w : ℕ → TopPhaseFibre i) (above : Bool)
    (hside : ∀ᶠ n in atTop, if above then axisA i < (w n).val else (w n).val < axisA i)
    (hw : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (axisA i))) :
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono σ ∧ Tendsto τ atTop atBot ∧
      Tendsto (fun n ↦ AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ)) ((upperOrbit i (w (σ n)).val).eval 0))
        atTop (𝓝 (AdaptiveMinimum.adaptiveRay (Iic 0) ((upperOrbit i (axisA i)).eval 0))) ∧
      Tendsto (fun n ↦ AdaptiveMinimum.adaptiveRay (univ : Set ℝ)
        (Φ (τ n) ((upperOrbit i (w (σ n)).val).eval 0)))
        atTop (𝓝 (AdaptiveMinimum.adaptiveRay univ (topFiniteSectorTail i above).val)) := by
  obtain ⟨σ, τ, a, hσ, hτ, hshort, hflow⟩ := topFiniteBreak_subseq i w hw
  let x n := (upperOrbit i (w (σ n)).val).eval 0
  have hcut : Tendsto (fun n ↦ Φ (τ n) (x n)) atTop (𝓝 a.val) := by
    let z : (univ : Set ℝ) := ⟨0, by simp⟩
    have h := (continuous_eval_const (F := C((univ : Set ℝ), TrineLevel)) z).continuousAt.tendsto.comp hflow
    change Tendsto (fun n ↦ Φ 0 (Φ (τ n) (x n))) atTop (𝓝 (Φ 0 a.val)) at h
    simpa only [Flow.map_zero_apply] using h
  have ha := topTail_affine a
  have hlim := (continuousAt_topTailCoordinate ha.1).tendsto.comp hcut
  have hs : ∀ᶠ n in atTop, topTailCoordinate (Φ (τ n) (x n)) < 0 ↔ finiteNegativeSign i above = true := by
    filter_upwards [hσ.tendsto_atTop.eventually hside] with n hn
    have h := topSource_affine i (w (σ n))
    exact (topTailCoordinate_negative_flow h.1 h.2 (τ n)).trans
      (finiteNegativeSign_iff i (w (σ n)).val above hn)
  have hsign : topTailCoordinate a.val < 0 ↔ finiteNegativeSign i above = true := by
    cases h : finiteNegativeSign i above with
    | false =>
      have hb : 0 ≤ topTailCoordinate a.val := ge_of_tendsto hlim
        (hs.mono fun _ h₁ ↦ le_of_not_gt (fun ht ↦ Bool.false_ne_true (h.symm.trans (h₁.1 ht))))
      exact ⟨fun ht ↦ (not_lt_of_ge hb ht).elim, fun ht ↦ (Bool.false_ne_true ht).elim⟩
    | true =>
      have hb : topTailCoordinate a.val ≤ 0 := le_of_tendsto hlim
        (hs.mono fun _ h₁ ↦ (h₁.2 h).le)
      exact ⟨fun _ ↦ rfl, fun _ ↦ lt_of_le_of_ne hb (topTailCoordinate_ne_zero ha.1 ha.2)⟩
  obtain ⟨b, hb⟩ := topMorseTailEquivSigns.surjective a
  change topTailOfSign b = a at hb
  have bool_eq {x y : Bool} (h : x = true ↔ y = true) : x = y := by
    cases x <;> cases y <;> simp_all
  have he : b = finiteNegativeSign i above := by
    exact bool_eq ((topTailOfSign_negative b).symm.trans (by simpa only [hb] using hsign))
  have hx : a = topFiniteSectorTail i above := hb.symm.trans (congrArg topTailOfSign he)
  exact ⟨σ, τ, hσ, hτ, hshort, hx ▸ hflow⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
