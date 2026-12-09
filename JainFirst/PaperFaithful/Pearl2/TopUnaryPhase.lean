module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells

/-!
# The exact upper unary incidence phases

For the same sheared gradient, the top input ray starts at the top
critical point. The degree-two output flag meets each actual based
diagonal circle at one specified phase distinct from the input mark.
-/

public noncomputable section

open Complex Filter Function Projectivization Set TauCeti Topology
open JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.TopUnary

open FirstUnaryBreaks FirstUnaryMorseBoundary Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "Ψ" => rp3SymmetricField_adapted.flow
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₂" => trineShearMorsePoint (2 : Fin 4)

private theorem projectiveStable_top_eq {q : ℙ ℝ (Fin 4 → ℝ)}
    (hq : q ∈ (Ψ).stableSet (coordinateLine 3)) : q = coordinateLine 3 := by
  have h := (rp3SymmetricField_mem_stableSet_iff _ _).1 hq
  induction q using Projectivization.ind with
  | h v hv =>
    have hj (j : Fin 4) (hj : j ≠ 3) : v j = 0 := by
      have hn := h.2 j (by omega)
      exact not_not.mp (fun hb ↦ hn ((mk_mem_affineOpen_iff j v hv).2 hb))
    rw [coordinateLine, mk_eq_mk_iff']
    refine ⟨v 3, ?_⟩
    change v 3 • Pi.single (3 : Fin 4) (1 : ℝ) = v
    ext j
    by_cases h : j = 3
    · subst j
      simp
    · simp [hj j h, h]

/-- Every actual forward ray to the top has its finite end at that point. -/
theorem input_start_eq_top {q : TrineLevel}
    (h : q ∈ (Φ).stableSet p₃) : q = p₃ := by
  apply trineShearCoordinates.injective
  exact (projectiveStable_top_eq ((stable_iff_projective 3 q).1 h)).trans
    (trineShearCoordinates_point 3).symm

private theorem trine_unstable_iff (k : Fin 4) (q : TrineLevel) :
    q ∈ (Φ).unstableSet (trineShearMorsePoint k) ↔
      trineShearCoordinates q ∈ (Ψ).unstableSet (coordinateLine k) := by
  rw [Flow.mem_unstableSet, Flow.mem_unstableSet]
  have h := trineShearCoordinates.toHomeomorph.isInducing.tendsto_nhds_iff
    (f := fun t : ℝ ↦ Φ t q) (y := trineShearMorsePoint k) (l := atBot)
  change _ ↔ Tendsto (fun t : ℝ ↦ trineShearCoordinates (Φ t q)) atBot
    (𝓝 (trineShearCoordinates (trineShearMorsePoint k))) at h
  simpa only [projective_flow, trineShearCoordinates_point] using h

private theorem shear_affineOpen_high (j : Fin 4) (hj : 2 ≤ j.val) (q : ℙ ℝ (Fin 4 → ℝ)) :
    shearDiffeomorph q ∈ affineOpen j ↔ q ∈ affineOpen j := by
  induction q using Projectivization.ind with
  | h v hv =>
    have h : j = 2 ∨ j = 3 := by omega
    rcases h with rfl | rfl <;>
      simp [shearDiffeomorph, coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff, shear]

private theorem unstable_two_projector (q : TrineLevel) :
    q ∈ (Φ).unstableSet p₂ ↔
      projector (projectiveTrineHomeomorph.symm q) 2 2 ≠ 0 ∧
      projector (projectiveTrineHomeomorph.symm q) 3 3 = 0 := by
  rw [trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff]
  let Q := projectiveTrineHomeomorph.symm q
  have hflag : (∀ j : Fin 4, 2 < j → trineShearCoordinates q ∉ affineOpen j) ↔
      trineShearCoordinates q ∉ affineOpen 3 := by
    refine ⟨fun h ↦ h 3 (by decide), fun h j hj ↦ ?_⟩
    have he : j = 3 := by omega
    simpa only [he] using h
  rw [hflag]
  change shearDiffeomorph Q ∈ affineOpen 2 ∧ shearDiffeomorph Q ∉ affineOpen 3 ↔ _
  rw [shear_affineOpen_high 2 (by decide), shear_affineOpen_high 3 (by decide)]
  have h2 : Q ∈ affineOpen 2 ↔ projector Q 2 2 ≠ 0 := by
    simpa only [not_not] using (not_congr (projector_apply_self_eq_zero_iff (p := Q) (i := 2))).symm
  rw [h2, ← projector_apply_self_eq_zero_iff]

private def phaseValue (i : Fin 3) : ℂ :=
  ![-1, ⟨-1 / 7, 4 * Real.sqrt 3 / 7⟩, ⟨-1 / 7, -4 * Real.sqrt 3 / 7⟩] i

private theorem phaseValue_norm (i : Fin 3) : ‖phaseValue i‖ = 1 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : ‖phaseValue i‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases i <;> norm_num [phaseValue] <;> nlinarith
  have h : (‖phaseValue i‖ - 1) * (‖phaseValue i‖ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · linarith [norm_nonneg (phaseValue i)]

/-- The boundary mark at the actual degree-two output incidence through the top. -/
def topPhase (i : Fin 3) : Circle :=
  ⟨phaseValue i, mem_sphere_zero_iff_norm.2 (phaseValue_norm i)⟩

theorem topPhase_ne_one (i : Fin 3) : topPhase i ≠ 1 := by
  intro h
  have hr := congrArg (fun w : Circle ↦ (w : ℂ).re) h
  fin_cases i <;> norm_num [topPhase, phaseValue] at hr

private theorem circle_square_coordinates (w : Circle) :
    (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (w : ℂ)
  rw [w.norm_coe, Complex.normSq_apply, ← pow_two, ← pow_two, one_pow] at h
  exact h

private theorem tangent_circle_eq {x y r : ℝ} (hn : x ^ 2 + y ^ 2 = 1)
    (hr : r ^ 2 = 3) (h : 7 + x - 4 * r * y = 0) :
    x = -1 / 7 ∧ y = 4 * r / 7 := by
  have hZero : (x + 1 / 7) ^ 2 + (y - 4 * r / 7) ^ 2 = 0 := by nlinarith only [hn, hr, h]
  have hx : (x + 1 / 7) ^ 2 = 0 := by nlinarith only [hZero, sq_nonneg (x + 1 / 7), sq_nonneg (y - 4 * r / 7)]
  have hy : (y - 4 * r / 7) ^ 2 = 0 := by linarith only [hZero, hx]
  have hex := mul_self_eq_zero.mp (by simpa only [pow_two] using hx)
  have hey := mul_self_eq_zero.mp (by simpa only [pow_two] using hy)
  exact ⟨by linarith only [hex], sub_eq_zero.mp hey⟩

theorem topProjector33_zero_iff (i : Fin 3) (w : Circle) :
    topProj i w 3 3 = 0 ↔ w = topPhase i := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : (-Real.sqrt 3) ^ 2 = 3 := by rw [neg_sq, hs]
  rw [(topBoundary_projector i w).2.1]
  constructor
  · intro h
    fin_cases i
    · have he : w = (-1 : Circle) := (circle_re_eq_neg_one_iff w).1 (by norm_num at h; linarith)
      apply Circle.ext
      rw [he]
      rfl
    · have he := tangent_circle_eq (circle_square_coordinates w) hs (by norm_num at h; linarith)
      apply Circle.ext
      apply Complex.ext
      · exact he.1
      · exact he.2
    · have he := tangent_circle_eq (circle_square_coordinates w) hn (by norm_num at h; linarith)
      apply Circle.ext
      apply Complex.ext
      · exact he.1
      · simpa [phaseValue, topPhase] using he.2
  · rintro rfl
    fin_cases i <;> norm_num [topPhase, phaseValue] <;> nlinarith

/-- There is exactly one physical output incidence on each normalized
based boundary through the top critical point. -/
theorem topPhase_unstable_iff (i : Fin 3) (w : Circle) :
    topBoundary i w ∈ (Φ).unstableSet p₂ ↔ w = topPhase i := by
  rw [unstable_two_projector]
  change topProj i w 2 2 ≠ 0 ∧ topProj i w 3 3 = 0 ↔ _
  rw [topProjector33_zero_iff]
  refine ⟨And.right, fun he ↦ ⟨?_, he⟩⟩
  subst w
  rw [(topBoundary_projector i (topPhase i)).1]
  fin_cases i <;> norm_num [topPhase, phaseValue]

end JainFirst.PaperFaithful.Pearl2.TopUnary
