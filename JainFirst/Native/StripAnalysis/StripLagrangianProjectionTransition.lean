module

public import JainFirst.Native.StripAnalysis.StripTransverseDiagonalGraph
import Mathlib.Tactic.NoncommRing

/-!
# A near-identity complex transition between nearby Lagrangian planes

The orthogonal-projector transition transports both orthogonal summands. Interpolating its
restriction to the moving plane preserves the Lagrangian property at each edge.
-/

public noncomputable section

open Function Module Set TauCeti
open scoped RealInnerProductSpace

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : AlmostComplexStructure V} {P Q : Submodule ℝ V}

local notation "Endomorphism" => (V →L[ℝ] V)

/-- The projector transition acts complex-linearly for compatible Lagrangian planes. -/
def stripProjectionTransition (p q : Endomorphism) : Endomorphism :=
  q * p + (1 - q) * (1 - p)

omit [FiniteDimensional ℝ V] in
theorem stripProjectionTransition_sub_one (p q : Endomorphism) (hp : IsIdempotentElem p) :
    stripProjectionTransition p q - 1 = (q - p) * (p + p - 1) := by
  have hp' : p * p = p := hp.eq
  unfold stripProjectionTransition
  calc
    _ = (q - p) * (p + p - 1) + (p * p - p) + (p * p - p) := by noncomm_ring
    _ = _ := by rw [hp', sub_self, add_zero, add_zero]

theorem stripProjectionTransition_apply_mem
    (p q : Submodule ℝ V) {x : V} (hx : x ∈ p) :
    stripProjectionTransition p.starProjection q.starProjection x = q.starProjection x := by
  change q.starProjection (p.starProjection x) +
    (1 - q.starProjection) ((1 - p.starProjection) x) = q.starProjection x
  simp [Submodule.starProjection_eq_self_iff.mpr hx]

theorem lagrangian_starProjection_apply_complex
    (hM : ∀ v w : V, ⟪v, w⟫ = ω v (J w)) (hP : ω.IsLagrangian P) (v : V) :
    P.starProjection (J v) = J (v - P.starProjection v) := by
  have hOrth : P.map J.toLinearMap = Pᗮ := lagrangian_map_complex_eq_orthogonal hM hP
  have hz : v - P.starProjection v ∈ Pᗮ := P.sub_starProjection_mem_orthogonal v
  obtain ⟨w, hw, hwv⟩ := Submodule.mem_map.mp (hOrth.symm ▸ hz)
  have hJP : J (v - P.starProjection v) ∈ P := by
    change J w = v - P.starProjection v at hwv
    rw [← hwv, J.apply_apply]
    exact P.neg_mem hw
  have hO : J (P.starProjection v) ∈ Pᗮ := hOrth ▸
    Submodule.mem_map_of_mem (P.orthogonalProjectionOnto v).property
  apply P.eq_starProjection_of_mem_orthogonal' hJP hO
  rw [map_sub]
  abel

/-- The transition exactly intertwines the fixed principal structure. -/
theorem stripProjectionTransition_intertwines
    (hM : ∀ v w : V, ⟪v, w⟫ = ω v (J w))
    (hP : ω.IsLagrangian P) (hQ : ω.IsLagrangian Q) (v : V) :
    stripProjectionTransition P.starProjection Q.starProjection (J v) =
      J (stripProjectionTransition P.starProjection Q.starProjection v) := by
  have hP₁ := lagrangian_starProjection_apply_complex hM hP
  have hQ₁ := lagrangian_starProjection_apply_complex hM hQ
  have hP₂ (v : V) : J v - P.starProjection (J v) = J (P.starProjection v) := by
    rw [hP₁, map_sub]
    abel
  have hQ₂ (v : V) : J v - Q.starProjection (J v) = J (Q.starProjection v) := by
    rw [hQ₁, map_sub]
    abel
  change Q.starProjection (P.starProjection (J v)) +
    ((J v - P.starProjection (J v)) - Q.starProjection (J v - P.starProjection (J v))) =
      J (Q.starProjection (P.starProjection v) +
        ((v - P.starProjection v) - Q.starProjection (v - P.starProjection v)))
  rw [hP₂, hP₁, hQ₂, hQ₁, map_add, map_sub]
  abel

/-- Moving a vector toward its orthogonal projection onto a second compatible
Lagrangian plane preserves a Lagrangian boundary plane whenever the blend stays injective. -/
theorem isLagrangian_map_projectionBlend
    (hJ : ω.Compatible J) (hM : ∀ v w : V, ⟪v, w⟫ = ω v (J w))
    (hP : ω.IsLagrangian P) (hQ : ω.IsLagrangian Q)
    (t : ℝ) (A : Endomorphism) (hi : Injective A)
    (hA : ∀ x ∈ P, A x = (1 - t) • x + t • Q.starProjection x) :
    ω.IsLagrangian (P.map A.toLinearMap) := by
  apply SymplecticForm.IsIsotropic.isLagrangian_of_finrank
  · apply SymplecticForm.isIsotropic_iff.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hp := SymplecticForm.isIsotropic_iff.mp hP.isIsotropic x hx y hy
    have hq := SymplecticForm.isIsotropic_iff.mp hQ.isIsotropic
      (Q.starProjection x) (Q.orthogonalProjectionOnto x).property
      (Q.starProjection y) (Q.orthogonalProjectionOnto y).property
    have hForm (v w : V) : ⟪J v, w⟫ = ω v w :=
      (hM (J v) w).trans (hJ.invariant_apply v w)
    have hJQ : J (Q.starProjection x) = J x - Q.starProjection (J x) := by
      rw [lagrangian_starProjection_apply_complex hM hQ x, map_sub]
      abel
    have hMix : ω (Q.starProjection x) y + ω x (Q.starProjection y) = 0 := by
      rw [← hForm (Q.starProjection x) y, ← hForm x (Q.starProjection y), hJQ,
        inner_sub_left, Q.inner_starProjection_left_eq_right, sub_add_cancel, hForm]
      exact hp
    change ω (A x) (A y) = 0
    rw [hA x hx, hA y hy]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    change (1 - t) * ((1 - t) * ω x y + t * ω (Q.starProjection x) y) +
      t * ((1 - t) * ω x (Q.starProjection y) +
        t * ω (Q.starProjection x) (Q.starProjection y)) = 0
    rw [hp, hq, mul_zero, zero_add, mul_zero, add_zero]
    linear_combination t * (1 - t) * hMix
  · rw [← (Submodule.equivMapOfInjective A.toLinearMap hi P).finrank_eq]
    exact hP.two_mul_finrank

end JainFirst.Native.StripAnalysis

