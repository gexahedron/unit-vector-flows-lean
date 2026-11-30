module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProjectiveFlags
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProjectiveFlags
import all JainFirst.Floer.V5.Cards.Morse3Projective
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.Disc

/-! The actual zero-class square and cube configurations for one nearby
triple, simultaneously in all cyclic orders. Each branch is an integral curve
of its own selected ordinary Morse field. -/

public noncomputable section

open Filter Function Metric Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "RP3" => ℙ ℝ (Fin 4 → ℝ)

/-- Three actual halves of the independently chosen gradient flows attached
at one physical point. The ordered left and right labels are retained. -/
structure PureY (D : Fin 3 → ProjectiveDiffeomorph) (a l r : Fin 3) (i j z : Fin 4) where
  node : TrineLevel
  left : ForwardEdge (cupInputField (D l)) node (cupInputPoint (D l) i)
  right : ForwardEdge (cupInputField (D r)) node (cupInputPoint (D r) j)
  output : BackwardEdge (cupInputField (D a)) node (cupInputPoint (D a) z)

/-- For any fixed chosen structure, the centre of the pure Y is its actual
constant holomorphic disc. -/
@[expose] def PureY.centerDisc {D a l r i j z} (y : PureY D a l r i j z)
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct) :
    HolomorphicDisc triangleModel triangle J := by
  refine ⟨⟨fun _ ↦ y.node.val, contMDiffOn_const, fun _ _ ↦ y.node.property⟩, ?_⟩
  intro w hw
  change mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ y.node.val) w Complex.I =
    J y.node.val (mfderiv 𝓘(ℝ, ℂ) triangleModel (fun _ ↦ y.node.val) w (1 : ℂ))
  simp

theorem PureY.centerDisc_eval {D a l r i j z} (y : PureY D a l r i j z)
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct) (b : discBoundary) :
    (y.centerDisc J).val.eval b = y.node := rfl

theorem PureY.centerDisc_relClass_zero {D a l r i j z} (y : PureY D a l r i j z)
    (J : SmoothAlmostComplexStructure triangleModel TrineProduct) :
    (y.centerDisc J).val.relClass = 0 := by
  apply V4.disc_relClass_eq_zero_of_not_nonconstant
  rintro ⟨_, _, h⟩
  exact h rfl

private def flagCondition (D : Fin 3 → ProjectiveDiffeomorph) (a l r : Fin 3) (i j z : Fin 4)
    (p : RP3) : Prop :=
  (D l p ∈ affineOpen i ∧ ∀ b : Fin 4, b < i → D l p ∉ affineOpen b) ∧
  (D r p ∈ affineOpen j ∧ ∀ b : Fin 4, b < j → D r p ∉ affineOpen b) ∧
  (D a p ∈ affineOpen z ∧ ∀ b : Fin 4, z < b → D a p ∉ affineOpen b)

private def pureYEquivFlags (D : Fin 3 → ProjectiveDiffeomorph) (a l r : Fin 3) (i j z : Fin 4) :
    PureY D a l r i j z ≃ {p : RP3 // flagCondition D a l r i j z p} := by
  have hs (c : Fin 3) (k : Fin 4) (q : TrineLevel) :
      q ∈ (cupInputField_adapted (D c)).flow.stableSet (cupInputPoint (D c) k) ↔
        D c (trineShearCoordinates q) ∈ affineOpen k ∧
          ∀ b : Fin 4, b < k → D c (trineShearCoordinates q) ∉ affineOpen b := by
    rw [mem_stableSet_projective_iff, rp3SymmetricField_mem_stableSet_iff]
  have hu (c : Fin 3) (k : Fin 4) (q : TrineLevel) :
      q ∈ (cupInputField_adapted (D c)).flow.unstableSet (cupInputPoint (D c) k) ↔
        D c (trineShearCoordinates q) ∈ affineOpen k ∧
          ∀ b : Fin 4, k < b → D c (trineShearCoordinates q) ∉ affineOpen b := by
    rw [mem_unstableSet_projective_iff, rp3SymmetricField_mem_unstableSet_iff]
  let toFlags (y : PureY D a l r i j z) : {p : RP3 // flagCondition D a l r i j z p} :=
    ⟨trineShearCoordinates y.node,
      (hs l i y.node).mp (Flow.mem_stableSet.2
        (y.left.flow_tendsto (cupInputField_adapted (D l)) isPreconnected_Ici (Ici_mem_atTop 0))),
      (hs r j y.node).mp (Flow.mem_stableSet.2
        (y.right.flow_tendsto (cupInputField_adapted (D r)) isPreconnected_Ici (Ici_mem_atTop 0))),
      (hu a z y.node).mp (Flow.mem_unstableSet.2
        (y.output.flow_tendsto (cupInputField_adapted (D a)) isPreconnected_Iic (Iic_mem_atBot 0)))⟩
  let fromFlags (p : {p : RP3 // flagCondition D a l r i j z p}) : PureY D a l r i j z := by
    let q := trineShearCoordinates.symm p.val
    have hq : flagCondition D a l r i j z (trineShearCoordinates q) := by
      simpa only [q, trineShearCoordinates.apply_symm_apply] using p.property
    exact ⟨q, HalfTrajectory.ofFlow (cupInputField_adapted (D l)) (Ici_mem_atTop 0)
      (Flow.mem_stableSet.1 ((hs l i q).mpr hq.1)),
      HalfTrajectory.ofFlow (cupInputField_adapted (D r)) (Ici_mem_atTop 0)
        (Flow.mem_stableSet.1 ((hs r j q).mpr hq.2.1)),
      HalfTrajectory.ofFlow (cupInputField_adapted (D a)) (Iic_mem_atBot 0)
        (Flow.mem_unstableSet.1 ((hu a z q).mpr hq.2.2))⟩
  have hinj : Injective toFlags := by
    intro y y' he
    have hn := trineShearCoordinates.injective (congrArg Subtype.val he)
    obtain ⟨p, f, g, k⟩ := y
    obtain ⟨q, f', g', k'⟩ := y'
    change p = q at hn
    subst q
    rw [HalfTrajectory.eq_of_same_node (cupInputField_adapted (D l)) isPreconnected_Ici f f',
      HalfTrajectory.eq_of_same_node (cupInputField_adapted (D r)) isPreconnected_Ici g g',
      HalfTrajectory.eq_of_same_node (cupInputField_adapted (D a)) isPreconnected_Iic k k']
  have hright (p : {p : RP3 // flagCondition D a l r i j z p}) : toFlags (fromFlags p) = p :=
    Subtype.ext (trineShearCoordinates.apply_symm_apply p.val)
  exact ⟨toFlags, fromFlags, fun y ↦ hinj (hright (toFlags y)), hright⟩

variable (t : ℝ) (h : IndependentFrames t) {a l r : Fin 3}

private theorem card_pureY_of_rows (i j z : Fin 4) (s : Fin 3 ↪ FrameRow)
    (hl : (l, i) ∉ range s) (hr : (r, j) ∉ range s) (ha : (a, z) ∉ range s)
    (hrows : ∀ p : RP3, VanishingRows t h s p ↔
      (∀ b : Fin 4, b < i → frameModels t h l p ∉ affineOpen b) ∧
      (∀ b : Fin 4, b < j → frameModels t h r p ∉ affineOpen b) ∧
      (∀ b : Fin 4, z < b → frameModels t h a p ∉ affineOpen b)) :
    Nat.card (PureY (frameModels t h) a l r i j z) = 1 := by
  obtain ⟨p, hp, hUnique⟩ := existsUnique_vanishingRows t h s (a, z) ha
  have hf (q : RP3) : VanishingRows t h s q ↔ flagCondition (frameModels t h) a l r i j z q := by
    constructor
    · intro hq
      have hc := (hrows q).mp hq
      exact ⟨⟨mem_affineOpen_of_vanishingRows t h s (l, i) hl hq, hc.1⟩,
        ⟨mem_affineOpen_of_vanishingRows t h s (r, j) hr hq, hc.2.1⟩,
        ⟨mem_affineOpen_of_vanishingRows t h s (a, z) ha hq, hc.2.2⟩⟩
    · rintro ⟨⟨_, hl'⟩, ⟨_, hr'⟩, _, ha'⟩
      exact (hrows q).mpr ⟨hl', hr', ha'⟩
  let : Unique {q : RP3 // flagCondition (frameModels t h) a l r i j z q} :=
    ⟨⟨p, (hf p).mp hp⟩, fun q ↦ Subtype.ext (hUnique q.val ((hf q.val).mpr q.property))⟩
  rw [Nat.card_congr (pureYEquivFlags _ a l r i j z), Nat.card_unique]

/-- The two degree-one inputs and degree-two output have exactly one actual
pure configuration for these three models. -/
theorem card_pureY_square (hlr : l ≠ r) :
    Nat.card (PureY (frameModels t h) a l r 1 1 2) = 1 := by
  let s : Fin 3 ↪ FrameRow := ⟨![(l, 0), (r, 0), (a, 3)], by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hlr]⟩
  refine card_pureY_of_rows t h 1 1 2 s ?_ ?_ ?_ ?_
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp [s] at hb
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp [s] at hb
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp [s] at hb
  intro p
  have hlt (b : Fin 4) : b < 1 ↔ b = 0 := by omega
  have hgt (b : Fin 4) : 2 < b ↔ b = 3 := by omega
  simp [VanishingRows, s, Fin.forall_fin_succ, hlt, hgt]

/-- The degree-one and degree-two inputs and degree-three output have exactly
one actual pure configuration for the same three models. -/
theorem card_pureY_cube (hlr : l ≠ r) :
    Nat.card (PureY (frameModels t h) a l r 1 2 3) = 1 := by
  let s : Fin 3 ↪ FrameRow := ⟨![(l, 0), (r, 0), (r, 1)], by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hlr]⟩
  refine card_pureY_of_rows t h 1 2 3 s ?_ ?_ ?_ ?_
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp [s, Ne.symm hlr] at hb
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp [s] at hb
  · rintro ⟨b, hb⟩
    fin_cases b <;> simp [s] at hb
  intro p
  have hlt₁ (b : Fin 4) : b < 1 ↔ b = 0 := by omega
  have hlt₂ (b : Fin 4) : b < 2 ↔ b = 0 ∨ b = 1 := by omega
  have hgt (b : Fin 4) : ¬ 3 < b := by omega
  simp [VanishingRows, s, Fin.forall_fin_succ, hlt₁, hlt₂, hgt]

/-- A single arbitrarily nearby choice of three ordinary Morse models has
these two actual counts simultaneously in all cyclic orders. The same models
have distinct physical minima in each other's stable minimum basins. -/
theorem exists_models_with_pure_square_cube (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, ∃ h : IndependentFrames t,
      CommonMinimumBasins (frameModels t h) ∧
      Injective (fun a ↦ cupInputPoint (frameModels t h a) 0) ∧
      ∀ a : Fin 3,
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 1 2) = 1 ∧
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 2 3) = 1 := by
  obtain ⟨t, ht, h⟩ := exists_independentFrames ε hε
  refine ⟨t, ht, h, frameModels_commonMinimumBasins t h, frameModels_minima_injective t h, ?_⟩
  intro a
  have hlr : a + 1 ≠ a + 2 := by fin_cases a <;> decide
  exact ⟨card_pureY_square t h hlr, card_pureY_cube t h hlr⟩

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
