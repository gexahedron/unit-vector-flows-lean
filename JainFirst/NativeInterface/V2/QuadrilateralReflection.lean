module

public import JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V4.Coherence
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
Conjugate a normalized marked disc and restore the counterclockwise order by
reversing the inputs. Punctures and open sides have different permutations.
The labels indexed after punctures reverse with `Fin.rev`.
-/

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

private theorem conj_closed : MapsTo (conj : ℂ → ℂ) closedDisc closedDisc := by
  intro z hz
  simpa only [mem_closedBall_zero_iff, norm_conj] using hz

private theorem conj_open : MapsTo (conj : ℂ → ℂ) openDisc openDisc := by
  intro z hz
  simpa only [mem_ball_zero_iff, norm_conj] using hz

private theorem conj_boundary : MapsTo (conj : ℂ → ℂ) discBoundary discBoundary := by
  intro z hz
  simpa only [mem_sphere_zero_iff_norm, norm_conj] using hz

/-- Reflecting the input and the output of a disc automorphism preserves its
holomorphic orientation. -/
def reflectDiscAutomorphism (f : DiscAutomorphism) : DiscAutomorphism where
  toFun z := conj (f.toFun (conj z))
  invFun z := conj (f.invFun (conj z))
  inverse := by
    constructor <;> intro z hz
    · simp only [conj_conj, f.inverse.1 (conj_closed hz)]
    · simp only [conj_conj, f.inverse.2 (conj_closed hz)]
  interior := conj_open.comp (f.interior.comp conj_open)
  interior_inv := conj_open.comp (f.interior_inv.comp conj_open)
  boundary := conj_boundary.comp (f.boundary.comp conj_boundary)
  boundary_inv := conj_boundary.comp (f.boundary_inv.comp conj_boundary)
  continuous := Complex.continuous_conj.continuousOn.comp (f.continuous.comp
    Complex.continuous_conj.continuousOn conj_closed) (f.mapsTo_closed.comp conj_closed)
  continuous_inv := Complex.continuous_conj.continuousOn.comp (f.continuous_inv.comp
    Complex.continuous_conj.continuousOn conj_closed) (f.mapsTo_closed_inv.comp conj_closed)
  holomorphic := by
    intro z hz
    have h := (f.holomorphic _ (conj_open hz)).differentiableAt (isOpen_ball.mem_nhds (conj_open hz))
    simpa only [Function.comp_def, conj_conj] using h.conj_conj.differentiableWithinAt
  holomorphic_inv := by
    intro z hz
    have h := (f.holomorphic_inv _ (conj_open hz)).differentiableAt
      (isOpen_ball.mem_nhds (conj_open hz))
    simpa only [Function.comp_def, conj_conj] using h.conj_conj.differentiableWithinAt

/-- On a triangle, reflection fixes the output and swaps the two inputs. -/
def reflectTriangleIndex : Fin 3 → Fin 3 := ![0, 2, 1]

/-- On a quadrilateral, reflection fixes the output and reverses all inputs. -/
def reflectQuadrilateralIndex : Fin 4 → Fin 4 := ![0, 3, 2, 1]

/-- Reflection of the side preceding a triangular puncture. -/
def reflectTriangleSideIndex : Fin 3 → Fin 3 := ![1, 0, 2]

/-- Reflection of the side preceding a quadrilateral puncture. -/
def reflectQuadrilateralSideIndex : Fin 4 → Fin 4 := ![1, 0, 3, 2]

private theorem reflectTriangleIndex_involutive : Involutive reflectTriangleIndex := by
  intro i
  fin_cases i <;> rfl

private theorem reflectQuadrilateralIndex_involutive : Involutive reflectQuadrilateralIndex := by
  intro i
  fin_cases i <;> rfl

private theorem reflectTriangleSideIndex_involutive : Involutive reflectTriangleSideIndex := by
  intro i
  fin_cases i <;> rfl

private theorem reflectQuadrilateralSideIndex_involutive : Involutive reflectQuadrilateralSideIndex := by
  intro i
  fin_cases i <;> rfl

/-- Reflection reverses the tuple of labels on arcs following the punctures. -/
def reflectDiscLabels {O : Type} {n : ℕ} (X : Fin (n + 1) → O) : Fin (n + 1) → O := X ∘ Fin.rev

@[simp] theorem reflectDiscLabels_reflectDiscLabels {O : Type} {n : ℕ} (X : Fin (n + 1) → O) :
    reflectDiscLabels (reflectDiscLabels X) = X := by
  funext i
  simp [reflectDiscLabels]

private theorem reflectTriangle_sideLabels {O : Type} (X : Fin 3 → O) (i : Fin 3) :
    FloerGeometry.sideLabels (reflectDiscLabels X) i = FloerGeometry.sideLabels X (reflectTriangleSideIndex i) := by
  fin_cases i <;> rfl

private theorem reflectQuadrilateral_sideLabels {O : Type} (X : Fin 4 → O) (i : Fin 4) :
    FloerGeometry.sideLabels (reflectDiscLabels X) i =
      FloerGeometry.sideLabels X (reflectQuadrilateralSideIndex i) := by
  fin_cases i <;> rfl

private abbrev α : ℝ := 2 * Real.pi / 3
private abbrev β : ℝ := 4 * Real.pi / 3
private abbrev τ : ℝ := 2 * Real.pi

private theorem turn_sub_α : τ - α = β := by unfold τ α β; ring
private theorem turn_sub_β : τ - β = α := by unfold τ α β; ring

private theorem normalizedQuadrilateral_angle_two (d : NormalizedDomain 3) :
    d.val.angle 2 ∈ Ioo α β := by
  constructor
  · change 2 * Real.pi / 3 < d.val.angle 2
    rw [← d.property.2.2 (1 : Fin 4) rfl]
    exact d.val.ordered (by decide : (1 : Fin 4) < 2)
  · change d.val.angle 2 < 4 * Real.pi / 3
    rw [← d.property.2.1]
    exact d.val.ordered (by decide : (2 : Fin 4) < Fin.last 3)

private def reflectedQuadrilateralDomain (d : NormalizedDomain 3) : Domain 3 where
  angle := ![0, α, τ - d.val.angle 2, β]
  angle_nonneg := by
    have h : d.val.angle 2 < 4 * Real.pi / 3 := (normalizedQuadrilateral_angle_two d).2
    intro i
    fin_cases i <;> simp [α, β, τ] <;> linarith [Real.pi_pos]
  angle_lt := by
    have h : 2 * Real.pi / 3 < d.val.angle 2 := (normalizedQuadrilateral_angle_two d).1
    intro i
    fin_cases i <;> simp [α, β, τ] <;> linarith [Real.pi_pos]
  ordered := by
    have h := normalizedQuadrilateral_angle_two d
    have h₁ : α < τ - d.val.angle 2 := by rw [← turn_sub_β]; exact sub_lt_sub_left h.2 _
    have h₂ : τ - d.val.angle 2 < β := by rw [← turn_sub_α]; exact sub_lt_sub_left h.1 _
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [α, β, τ] <;> linarith [Real.pi_pos]

/-- Reflection on the normalized four-pointed moduli interval. -/
def reflectQuadrilateral (d : NormalizedDomain 3) : NormalizedDomain 3 :=
  ⟨reflectedQuadrilateralDomain d, rfl, rfl, by
    intro i hi
    have he : i = 1 := Fin.ext hi
    subst i
    rfl⟩

private theorem domain_eq_of_reflection_angles {n : ℕ} {d e : Domain n} (h : d.angle = e.angle) : d = e := by
  cases d
  cases e
  cases h
  rfl

@[simp] theorem reflectQuadrilateral_reflect (d : NormalizedDomain 3) :
    reflectQuadrilateral (reflectQuadrilateral d) = d := by
  apply Subtype.ext
  apply domain_eq_of_reflection_angles
  funext i
  fin_cases i
  · exact d.property.1.symm
  · exact (d.property.2.2 1 rfl).symm
  · change τ - (τ - d.val.angle 2) = d.val.angle 2
    ring
  · exact d.property.2.1.symm

private theorem reflectQuadrilateral_continuous : Continuous reflectQuadrilateral := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  have hang : Continuous (fun d : NormalizedDomain 3 ↦ d.val.angle 2) :=
    (continuous_apply 2).comp ((show Continuous (fun d : Domain 3 ↦ d.angle) from continuous_induced_dom).comp
      continuous_subtype_val)
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · change Continuous (fun e : NormalizedDomain 3 ↦ τ - e.val.angle 2)
    exact (continuous_const (y := τ)).sub hang
  · exact continuous_const

/-- Reflection is an involutive homeomorphism of the actual normalized interval. -/
def reflectQuadrilateralHomeomorph : NormalizedDomain 3 ≃ₜ NormalizedDomain 3 where
  toFun := reflectQuadrilateral
  invFun := reflectQuadrilateral
  left_inv := reflectQuadrilateral_reflect
  right_inv := reflectQuadrilateral_reflect
  continuous_toFun := reflectQuadrilateral_continuous
  continuous_invFun := reflectQuadrilateral_continuous

private def circlePhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private theorem circlePhase_turn (t : ℝ) : circlePhase (t + τ) = circlePhase t :=
  congrArg Subtype.val (Circle.exp_add_two_pi t)

private theorem circlePhase_reflect (t : ℝ) : circlePhase (τ - t) = conj (circlePhase t) := by
  have h : τ - t = -t + τ := by ring
  rw [h, circlePhase_turn, circlePhase, circlePhase, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I]

/-- The marks of the normalized triangle are invariant under conjugation with
input reversal. -/
theorem normalizedTriangle_reflect_puncture (i : Fin 3) :
    normalizedTriangle.puncture i = conj (normalizedTriangle.puncture (reflectTriangleIndex i)) := by
  fin_cases i
  · change circlePhase 0 = conj (circlePhase 0)
    simp [circlePhase]
  · change circlePhase α = conj (circlePhase β)
    rw [← circlePhase_reflect, turn_sub_β]
  · change circlePhase β = conj (circlePhase α)
    rw [← circlePhase_reflect, turn_sub_α]

/-- The normalized reflected quadrilateral has the actual conjugate marks. -/
theorem reflectQuadrilateral_puncture (d : NormalizedDomain 3) (i : Fin 4) :
    (reflectQuadrilateral d).val.puncture i = conj (d.val.puncture (reflectQuadrilateralIndex i)) := by
  fin_cases i
  · change circlePhase 0 = conj (circlePhase (d.val.angle 0))
    rw [d.property.1]
    simp [circlePhase]
  · change circlePhase α = conj (circlePhase (d.val.angle (Fin.last 3)))
    rw [d.property.2.1, ← circlePhase_reflect, turn_sub_β]
  · exact circlePhase_reflect (d.val.angle 2)
  · change circlePhase β = conj (circlePhase (d.val.angle 1))
    rw [d.property.2.2 (1 : Fin 4) rfl, ← circlePhase_reflect, turn_sub_α]

private theorem conjugate_phase_Ioo (l u : ℝ) :
    (conj : ℂ → ℂ) '' (circlePhase '' Ioo l u) = circlePhase '' Ioo (τ - u) (τ - l) := by
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨τ - t, ⟨sub_lt_sub_left ht.2 _, sub_lt_sub_left ht.1 _⟩, circlePhase_reflect t⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨circlePhase (τ - t), ⟨τ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, ?_⟩
    rw [circlePhase_reflect, conj_conj]

private theorem circlePhase_unwrap (u : ℝ) :
    circlePhase '' Ioo (u - τ) 0 = circlePhase '' Ioo u τ := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + τ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circlePhase_turn t⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - τ, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      by simpa only [sub_add_cancel] using (circlePhase_turn (t - τ)).symm⟩

private theorem normalizedTriangle_side_zero : normalizedTriangle.side 0 = circlePhase '' Ioo β τ :=
  circlePhase_unwrap β

private theorem normalizedTriangle_side_one : normalizedTriangle.side 1 = circlePhase '' Ioo 0 α := rfl
private theorem normalizedTriangle_side_two : normalizedTriangle.side 2 = circlePhase '' Ioo α β := rfl

private theorem normalizedQuadrilateral_side_zero (d : NormalizedDomain 3) : d.val.side 0 = circlePhase '' Ioo β τ := by
  change circlePhase '' Ioo (d.val.angle (Fin.last 3) - τ) (d.val.angle 0) = _
  rw [d.property.1, d.property.2.1, circlePhase_unwrap]

private theorem normalizedQuadrilateral_side_one (d : NormalizedDomain 3) : d.val.side 1 = circlePhase '' Ioo 0 α := by
  change circlePhase '' Ioo (d.val.angle 0) (d.val.angle 1) = _
  rw [d.property.1, d.property.2.2 (1 : Fin 4) rfl]

private theorem normalizedQuadrilateral_side_two (d : NormalizedDomain 3) :
    d.val.side 2 = circlePhase '' Ioo α (d.val.angle 2) := by
  change circlePhase '' Ioo (d.val.angle 1) (d.val.angle 2) = _
  rw [d.property.2.2 (1 : Fin 4) rfl]

private theorem normalizedQuadrilateral_side_three (d : NormalizedDomain 3) :
    d.val.side 3 = circlePhase '' Ioo (d.val.angle 2) β := by
  change circlePhase '' Ioo (d.val.angle 2) (d.val.angle (Fin.last 3)) = _
  rw [d.property.2.1]

/-- The wrapped output arc becomes the first input arc and vice versa. -/
theorem normalizedTriangle_reflect_side (i : Fin 3) :
    (conj : ℂ → ℂ) '' normalizedTriangle.side i = normalizedTriangle.side (reflectTriangleSideIndex i) := by
  fin_cases i
  · change (conj : ℂ → ℂ) '' normalizedTriangle.side 0 = normalizedTriangle.side 1
    rw [normalizedTriangle_side_zero, normalizedTriangle_side_one, conjugate_phase_Ioo, sub_self, turn_sub_β]
  · change (conj : ℂ → ℂ) '' normalizedTriangle.side 1 = normalizedTriangle.side 0
    rw [normalizedTriangle_side_zero, normalizedTriangle_side_one, conjugate_phase_Ioo, sub_zero, turn_sub_α]
  · change (conj : ℂ → ℂ) '' normalizedTriangle.side 2 = normalizedTriangle.side 2
    rw [normalizedTriangle_side_two, conjugate_phase_Ioo, turn_sub_α, turn_sub_β]

/-- Reflected sides use the shifted permutation, including the wrapped arc. -/
theorem reflectQuadrilateral_image_side (d : NormalizedDomain 3) (i : Fin 4) :
    (conj : ℂ → ℂ) '' (reflectQuadrilateral d).val.side i = d.val.side (reflectQuadrilateralSideIndex i) := by
  fin_cases i
  · change (conj : ℂ → ℂ) '' (reflectQuadrilateral d).val.side 0 = d.val.side 1
    rw [normalizedQuadrilateral_side_zero, normalizedQuadrilateral_side_one, conjugate_phase_Ioo, sub_self, turn_sub_β]
  · change (conj : ℂ → ℂ) '' (reflectQuadrilateral d).val.side 1 = d.val.side 0
    rw [normalizedQuadrilateral_side_zero, normalizedQuadrilateral_side_one, conjugate_phase_Ioo, sub_zero, turn_sub_α]
  · change (conj : ℂ → ℂ) '' (reflectQuadrilateral d).val.side 2 = d.val.side 3
    rw [normalizedQuadrilateral_side_two, normalizedQuadrilateral_side_three, conjugate_phase_Ioo, turn_sub_α]
    change circlePhase '' Ioo (τ - (τ - d.val.angle 2)) β = _
    rw [sub_sub_cancel]
  · change (conj : ℂ → ℂ) '' (reflectQuadrilateral d).val.side 3 = d.val.side 2
    rw [normalizedQuadrilateral_side_two, normalizedQuadrilateral_side_three, conjugate_phase_Ioo, turn_sub_β]
    change circlePhase '' Ioo α (τ - (τ - d.val.angle 2)) = _
    rw [sub_sub_cancel]

/-- Complex conjugation preserves the punctured normalized triangle. -/
theorem reflect_normalizedTriangle_surface : MapsTo (conj : ℂ → ℂ)
    normalizedTriangle.surface normalizedTriangle.surface := by
  intro z hz
  refine ⟨conj_closed hz.1, ?_⟩
  rintro ⟨i, hi⟩
  have h := congrArg (conj : ℂ → ℂ) hi
  rw [normalizedTriangle_reflect_puncture i, conj_conj, conj_conj] at h
  exact hz.2 ⟨reflectTriangleIndex i, h⟩

/-- Complex conjugation sends the original punctured quadrilateral to the
reflected one, including their boundary arcs. -/
theorem reflectQuadrilateral_mapsTo_surface (d : NormalizedDomain 3) :
    MapsTo (conj : ℂ → ℂ) d.val.surface (reflectQuadrilateral d).val.surface := by
  intro z hz
  refine ⟨conj_closed hz.1, ?_⟩
  rintro ⟨i, hi⟩
  have h := congrArg (conj : ℂ → ℂ) hi
  rw [reflectQuadrilateral_puncture d i, conj_conj, conj_conj] at h
  exact hz.2 ⟨reflectQuadrilateralIndex i, h⟩

private theorem reflectQuadrilateral_side_forward (d : NormalizedDomain 3) {z : ℂ}
    {i : Fin 4} (hz : z ∈ d.val.side i) :
    conj z ∈ (reflectQuadrilateral d).val.side (reflectQuadrilateralSideIndex i) := by
  have hEq := reflectQuadrilateral_image_side d (reflectQuadrilateralSideIndex i)
  rw [reflectQuadrilateralSideIndex_involutive i] at hEq
  rw [← hEq] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  simpa only [conj_conj] using hw

/-- The reflection of the actual labelled component limit. Both the input
cluster map and the shifted boundary-side map are transported. -/
theorem reflectQuadrilateral_componentLimit {O : Type} {X : Fin 4 → O} {Y : Fin 3 → O}
    (ds : ℕ → NormalizedDomain 3) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (h : Floer.V4.ComponentLimit X Y (fun k ↦ (ds k).val) normalizedTriangle φ π) :
    Floer.V4.ComponentLimit (reflectDiscLabels X) (reflectDiscLabels Y)
      (fun k ↦ (reflectQuadrilateral (ds k)).val) normalizedTriangle
      (fun k ↦ reflectDiscAutomorphism (φ k)) (reflectTriangleIndex ∘ π ∘ reflectQuadrilateralIndex) := by
  refine ⟨reflectTriangleIndex_involutive.surjective.comp (h.1.comp reflectQuadrilateralIndex_involutive.surjective),
    ?_, ?_, ?_⟩
  · change reflectTriangleIndex (π 0) = 0
    rw [h.2.1]
    rfl
  · intro i
    let j := reflectQuadrilateralIndex i
    change Tendsto (fun k ↦ (reflectDiscAutomorphism (φ k)).invFun ((reflectQuadrilateral (ds k)).val.puncture i))
      atTop (𝓝 (normalizedTriangle.puncture (reflectTriangleIndex (π j))))
    rw [normalizedTriangle_reflect_puncture (reflectTriangleIndex (π j)), reflectTriangleIndex_involutive (π j)]
    refine (Complex.continuous_conj.continuousAt.tendsto.comp (h.2.2.1 j)).congr fun k ↦ ?_
    simp only [Function.comp_def, reflectDiscAutomorphism, reflectQuadrilateral_puncture, conj_conj, j]
  · intro i z hz
    have hz' : conj z ∈ normalizedTriangle.side (reflectTriangleSideIndex i) := by
      rw [← normalizedTriangle_reflect_side]
      exact mem_image_of_mem _ hz
    filter_upwards [h.2.2.2 _ _ hz'] with k hk
    obtain ⟨j, hj, hlabel⟩ := hk
    refine ⟨reflectQuadrilateralSideIndex j, reflectQuadrilateral_side_forward (ds k) hj, ?_⟩
    rw [reflectQuadrilateral_sideLabels, reflectTriangle_sideLabels, reflectQuadrilateralSideIndex_involutive]
    exact hlabel

end JainFirst.NativeInterface.V2
