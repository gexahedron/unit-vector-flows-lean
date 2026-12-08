module

public import JainFirst.Floer.DiscPotential
public import JainFirst.StableExtractionReparametrize
public import JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
# Marked representatives normalized to the mark `1`

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`.

An element of a marked evaluation fibre is a point of the quotient `DiscModuli J 1 B`; a marked
representative has a variable mark. The record attaches a representative whose sole boundary mark has
been normalized to `1`, normalized TOGETHER with the map:

* `discRotation ζ`: the rotation `z ↦ ζ z` of the disc, `‖ζ‖ = 1`;
* `normalizeMarked u`: the map `z ↦ u (m z)` with mark `1`, where `m` is the actual mark of `u`;
  `normalizeMarked_mk`: it is the same point of the marked quotient;
* `NormalizedRep a`: the normalized representatives of a Maslov-two evaluation-fibre element `a`
  (same class, same quotient point, mark `1`); `normalizedOut a` is one of them, and
  `normalizedRep_apply_one`: its value at `1` is the evaluation point;
* `exists_reparam_of_normalized`: two normalized representatives of one quotient point differ by a
  disc automorphism fixing `1`.
-/

@[expose] public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DiscFaceBuildings

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The rotation `z ↦ ζ z` of the disc, for `‖ζ‖ = 1`, as a disc automorphism. -/
def discRotation (ζ : ℂ) (hζ : ‖ζ‖ = 1) : DiscAutomorphism where
  toFun z := ζ * z
  invFun z := ζ⁻¹ * z
  inverse := by
    have hne : ζ ≠ 0 := norm_pos_iff.1 (hζ ▸ one_pos)
    constructor <;> intro z _ <;> simp [hne]
  interior := fun z hz ↦ mem_ball_zero_iff.2 (by
    simpa only [norm_mul, hζ, one_mul] using mem_ball_zero_iff.1 hz)
  interior_inv := fun z hz ↦ mem_ball_zero_iff.2 (by
    simpa only [norm_mul, norm_inv, hζ, inv_one, one_mul] using mem_ball_zero_iff.1 hz)
  boundary := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    simp only [norm_mul, hζ, mem_sphere_zero_iff_norm.1 hz, mul_one])
  boundary_inv := fun z hz ↦ mem_sphere_zero_iff_norm.2 (by
    simp only [norm_mul, norm_inv, hζ, inv_one, mem_sphere_zero_iff_norm.1 hz, mul_one])
  continuous := (continuous_const.mul continuous_id).continuousOn
  continuous_inv := (continuous_const.mul continuous_id).continuousOn
  holomorphic := by intro z _; fun_prop
  holomorphic_inv := by intro z _; fun_prop

theorem discRotation_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (z : ℂ) : (discRotation ζ hζ).toFun z = ζ * z :=
  rfl

/-- The point `1` of the boundary circle. -/
def oneBoundary : discBoundary := ⟨1, by simp⟩

/-- The single mark `1`. -/
def markOne : Fin 1 ↪ discBoundary := ⟨fun _ ↦ oneBoundary, fun i j _ ↦ Subsingleton.elim i j⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M} {B : DiscClass L}

/-- The actual mark of a one-marked disc, as a complex number. -/
def markPoint (u : MarkedDisc J 1 B) : ℂ := ((u.mark 0 : discBoundary) : ℂ)

theorem norm_markPoint (u : MarkedDisc J 1 B) : ‖markPoint u‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (u.mark 0).property

/-- **Normalization of a marked representative together with its map**: `z ↦ u (m z)`, with mark `1`,
where `m` is the actual mark of `u`. -/
def normalizeMarked (u : MarkedDisc J 1 B) : MarkedDisc J 1 B where
  map := u.map.reparametrize (discRotation (markPoint u) (norm_markPoint u))
  class_eq := by
    have h := Disc.relClass_reparametrize u.map.val
      (discRotation (markPoint u) (norm_markPoint u))
    refine Eq.trans ?_ (h.trans u.class_eq)
    exact V4.disc_relClass_eq_of_eqOn (fun _ _ ↦ rfl)
  mark := markOne

theorem normalizeMarked_apply (u : MarkedDisc J 1 B) (z : ℂ) :
    (normalizeMarked u).map.val z = u.map.val (markPoint u * z) := rfl

theorem normalizeMarked_mark (u : MarkedDisc J 1 B) :
    ((normalizeMarked u).mark 0 : ℂ) = 1 := rfl

/-- The normalization is a joint reparametrization of the map and the mark. -/
theorem reparametrized_normalizeMarked (u : MarkedDisc J 1 B) :
    MarkedDisc.Reparametrized u (normalizeMarked u) := by
  have hne : markPoint u ≠ 0 := norm_pos_iff.1 ((norm_markPoint u) ▸ one_pos)
  refine ⟨(discRotation (markPoint u) (norm_markPoint u)).symm, fun z _ ↦ ?_, fun i ↦ ?_⟩
  · change u.map.val z = u.map.val (markPoint u * ((markPoint u)⁻¹ * z))
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    change (markPoint u)⁻¹ * markPoint u = 1
    exact inv_mul_cancel₀ hne

/-- The normalization stays at the same point of the marked quotient. -/
theorem normalizeMarked_mk (u : MarkedDisc J 1 B) :
    (Quotient.mk _ (normalizeMarked u) : DiscModuli J 1 B) = Quotient.mk _ u :=
  (Quotient.sound (reparametrized_normalizeMarked u)).symm

/-- Two representatives of one quotient point, both with mark `1`, differ by a disc automorphism
fixing `1`. -/
theorem exists_reparam_of_normalized {v v' : MarkedDisc J 1 B}
    (h : (Quotient.mk _ v : DiscModuli J 1 B) = Quotient.mk _ v')
    (hv : (v.mark 0 : ℂ) = 1) (hv' : (v'.mark 0 : ℂ) = 1) :
    ∃ f : DiscAutomorphism, EqOn v.map.val (v'.map.val ∘ f.toFun) closedDisc ∧ f.toFun 1 = 1 := by
  obtain ⟨f, hf, hm⟩ := Quotient.exact h
  refine ⟨f, hf, ?_⟩
  have h0 := hm 0
  rwa [hv, hv'] at h0

/-- The normalized representatives of a Maslov-two evaluation-fibre element: marked discs in its
class, at its quotient point, with mark `1`. -/
def NormalizedRep {μ : DiscClass L → ℤ} {p : L} (a : MaslovTwoEvaluationFiber J μ p) :=
  {v : MarkedDisc J 1 a.1.val // (Quotient.mk _ v : DiscModuli J 1 a.1.val) = a.2.val ∧
    (v.mark 0 : ℂ) = 1}

/-- The normalization of the chosen representative of the fibre element. -/
def normalizedOut {μ : DiscClass L → ℤ} {p : L} (a : MaslovTwoEvaluationFiber J μ p) :
    NormalizedRep a :=
  ⟨normalizeMarked (Quotient.out a.2.val),
    (normalizeMarked_mk _).trans (Quotient.out_eq a.2.val), normalizeMarked_mark _⟩

/-- Every marked representative of the fibre element normalizes to a normalized representative. -/
def NormalizedRep.ofRep {μ : DiscClass L → ℤ} {p : L} (a : MaslovTwoEvaluationFiber J μ p)
    (u : MarkedDisc J 1 a.1.val) (hu : (Quotient.mk _ u : DiscModuli J 1 a.1.val) = a.2.val) :
    NormalizedRep a :=
  ⟨normalizeMarked u, (normalizeMarked_mk u).trans hu, normalizeMarked_mark u⟩

/-- A normalized representative takes the evaluation point of the fibre at `1`. -/
theorem normalizedRep_apply_one {μ : DiscClass L → ℤ} {p : L}
    {a : MaslovTwoEvaluationFiber J μ p} (v : NormalizedRep a) :
    v.val.map.val 1 = (p : M) := by
  have he : DiscModuli.eval (0 : Fin 1)
      (Quotient.mk _ v.val : DiscModuli J 1 a.1.val) = p := by
    rw [v.property.1]
    exact a.2.property
  have h := congrArg Subtype.val he
  change v.val.map.val (v.val.mark 0) = (p : M) at h
  rwa [v.property.2] at h

/-- A normalized representative has the class of the fibre element. -/
theorem normalizedRep_class {μ : DiscClass L → ℤ} {p : L}
    {a : MaslovTwoEvaluationFiber J μ p} (v : NormalizedRep a) :
    v.val.map.val.relClass = a.1.val :=
  v.val.class_eq

/-- A Maslov-two fibre disc is nonconstant on the closed disc when `μ 0 ≠ 2`. -/
theorem normalizedRep_nonconstant {μ : DiscClass L → ℤ} {p : L} (hμ : μ 0 ≠ 2)
    {a : MaslovTwoEvaluationFiber J μ p} (v : NormalizedRep a) :
    v.val.map.val.Nonconstant := by
  by_contra hc
  have h0 := V4.disc_relClass_eq_zero_of_not_nonconstant v.val.map.val hc
  rw [normalizedRep_class v] at h0
  exact hμ (h0 ▸ a.1.property)

end JainFirst.Unconditional.DiscFaceBuildings
