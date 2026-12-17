module

public import JainFirst.Pairwise.GraphVertexEndReadEquiv

/-! A graph strip tube with different local radii uses a positive block
dilation, not the minimum radius of its factors. In the native product
sup norm its unit ball is exactly the product of those local balls. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "R" => vertexEndReadEquiv G φ

omit [Fintype V] in
/-- The native dart supremum bound is exactly the block supremum bound.
This does not compare the norms of any of the physical spectral gauges. -/
theorem norm_lt_iff_vertexEndRead (w : W) {a : ℝ} (ha : 0 < a) :
    ‖w‖ < a ↔ ∀ v, ‖R w v‖ < a := by
  rw [pi_norm_lt_iff ha]
  simp only [vertexEndReadEquiv_apply, vertexEndRead_apply, Prod.norm_def, max_lt_iff]
  constructor
  · intro h v
    exact ⟨h _, h _, h _⟩
  · intro h d
    obtain ⟨⟨v,i⟩,rfl⟩ := (e).surjective d
    have hv := h v
    fin_cases i
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2

/-- Insert the local radius after reading the physical vertex coordinates. -/
def baseTubeLocalFibre (r : V → ℝ) : W →L[ℝ] (V → Z) :=
  ContinuousLinearMap.pi (fun v ↦ r v • vertexEndRead G φ v)

omit [Fintype V] [Fintype E] in
@[simp] theorem baseTubeLocalFibre_apply (r : V → ℝ) (w : W) (v : V) :
    baseTubeLocalFibre G φ r w v = r v • R w v := by
  rw [vertexEndReadEquiv_apply]
  rfl

omit [Fintype V] in
theorem norm_lt_one_iff_baseTubeLocalFibre (r : V → ℝ) (hr : ∀ v, 0 < r v) (w : W) :
    ‖w‖ < 1 ↔ ∀ v, ‖baseTubeLocalFibre G φ r w v‖ < r v := by
  rw [norm_lt_iff_vertexEndRead G φ w zero_lt_one]
  simp only [baseTubeLocalFibre_apply, norm_smul, Real.norm_eq_abs,
    fun v ↦ abs_of_pos (hr v)]
  exact forall_congr' fun v ↦ by
    conv_rhs => rhs; rw [← mul_one (r v)]
    exact (mul_lt_mul_iff_right₀ (hr v)).symm

/-- Reassemble accepted local coordinates after dividing out each actual
radius; this changes neither the local state nor the analytic weight. -/
def baseTubeDartFibre (r : V → ℝ) : (V → Z) →L[ℝ] W :=
  (R).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun v ↦ (r v)⁻¹ • ContinuousLinearMap.proj v))

omit [Fintype V] [Fintype E] in
theorem baseTubeDartFibre_apply (r : V → ℝ) (x : V → Z) :
    baseTubeDartFibre G φ r x = (R).symm (fun v ↦ (r v)⁻¹ • x v) := rfl

omit [Fintype V] [Fintype E] in
@[simp] theorem baseTubeLocalFibre_dartFibre (r : V → ℝ) (hr : ∀ v, 0 < r v) (x : V → Z) :
    baseTubeLocalFibre G φ r (baseTubeDartFibre G φ r x) = x := by
  ext v : 1
  simp [baseTubeDartFibre_apply, smul_smul, ne_of_gt (hr v)]

omit [Fintype V] [Fintype E] in
@[simp] theorem baseTubeDartFibre_localFibre (r : V → ℝ) (hr : ∀ v, 0 < r v) (w : W) :
    baseTubeDartFibre G φ r (baseTubeLocalFibre G φ r w) = w := by
  rw [baseTubeDartFibre_apply]
  apply (R).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext v
  simp [smul_smul, ne_of_gt (hr v)]

omit [Fintype V] in
/-- The normalized unit dart fibre maps bijectively to the full product of
local tube fibres, even at off-centre coordinates. -/
theorem baseTubeLocalFibre_bijOn (r : V → ℝ) (hr : ∀ v, 0 < r v) :
    BijOn (baseTubeLocalFibre G φ r) {w | ‖w‖ < 1} {x | ∀ v, ‖x v‖ < r v} := by
  have hn := norm_lt_one_iff_baseTubeLocalFibre G φ r hr
  refine ⟨fun w hw ↦ (hn w).mp hw, ?_, ?_⟩
  · intro w₁ _ w₂ _ h
    simpa only [baseTubeDartFibre_localFibre G φ r hr] using
      congrArg (baseTubeDartFibre G φ r) h
  · intro x hx
    refine ⟨baseTubeDartFibre G φ r x, (hn _).mpr ?_, baseTubeLocalFibre_dartFibre G φ r hr x⟩
    rwa [baseTubeLocalFibre_dartFibre G φ r hr]

end JainFirst.Pairwise.GraphCoefficients

/-- info: 'JainFirst.Pairwise.GraphCoefficients.norm_lt_iff_vertexEndRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.norm_lt_iff_vertexEndRead

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_apply

/-- info: 'JainFirst.Pairwise.GraphCoefficients.norm_lt_one_iff_baseTubeLocalFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.norm_lt_one_iff_baseTubeLocalFibre

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre_apply

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_dartFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_dartFibre

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre_localFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseTubeDartFibre_localFibre

/-- info: 'JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.baseTubeLocalFibre_bijOn
