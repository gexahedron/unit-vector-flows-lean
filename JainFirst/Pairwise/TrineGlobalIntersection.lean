module

public import JainFirst.Pairwise.TrineGlobalEmbeddings
public import JainFirst.Pairwise.TrineGlobalAntipodal
import Mathlib.Tactic.LinearCombination

/-! The two explicit clean circles exhaust the literal global intersection.
The only algebraic input is the factorization of the unit-complex trine
relation into the two primitive cube-root phases. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped Manifold ContDiff EuclideanSpace

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

private theorem trine_phase_sum :
    (Circle.exp (2*Real.pi/3) : ℂ)+(Circle.exp (-(2*Real.pi/3)) : ℂ)=-1 := by
  have hc : Real.cos (2*Real.pi/3)=-(1/2) := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.cos_pi_sub,Real.cos_pi_div_three]
  rw [Circle.coe_exp,Circle.coe_exp]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.exp_ofReal_mul_I_re,Real.cos_neg,hc,
      Complex.neg_re,Complex.one_re]
    norm_num
  · simp only [Complex.add_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg,
      Complex.neg_im,Complex.one_im,neg_zero,add_neg_cancel]

private theorem trine_phase_mul :
    (Circle.exp (2*Real.pi/3) : ℂ)*(Circle.exp (-(2*Real.pi/3)) : ℂ)=1 := by
  rw [← Circle.coe_mul,← Circle.exp_add]
  simp

/-- Three unit complex numbers summing to zero are the two ordered equilateral
triples obtained from their first entry. -/
theorem circle_triple_sum_zero_classification (a b c : Circle)
    (h : (a : ℂ)+(b : ℂ)+(c : ℂ)=0) :
    (b=a*Circle.exp (2*Real.pi/3) ∧ c=a*Circle.exp (-(2*Real.pi/3))) ∨
    (b=a*Circle.exp (-(2*Real.pi/3)) ∧ c=a*Circle.exp (2*Real.pi/3)) := by
  have hi : (a : ℂ)⁻¹+(b : ℂ)⁻¹+(c : ℂ)⁻¹=0 := by
    have hh := congrArg (starRingEnd ℂ) h
    simpa only [map_add,map_zero,← Circle.coe_inv_eq_conj,Circle.coe_inv] using hh
  have hsym : (a : ℂ)*(b : ℂ)+(a : ℂ)*(c : ℂ)+(b : ℂ)*(c : ℂ)=0 := by
    field_simp [Circle.coe_ne_zero] at hi
    linear_combination hi
  have hp : (b : ℂ)^2+(a : ℂ)*(b : ℂ)+(a : ℂ)^2=0 := by
    linear_combination ((a : ℂ)+(b : ℂ))*h-hsym
  have hf : ((b : ℂ)-(a : ℂ)*(Circle.exp (2*Real.pi/3) : ℂ))*
      ((b : ℂ)-(a : ℂ)*(Circle.exp (-(2*Real.pi/3)) : ℂ))=0 := by
    calc
      _ = (b : ℂ)^2-(a : ℂ)*(b : ℂ)*
        ((Circle.exp (2*Real.pi/3) : ℂ)+(Circle.exp (-(2*Real.pi/3)) : ℂ))+
        (a : ℂ)^2*((Circle.exp (2*Real.pi/3) : ℂ)*
          (Circle.exp (-(2*Real.pi/3)) : ℂ)) := by ring
      _ = 0 := by rw [trine_phase_sum,trine_phase_mul]; linear_combination hp
  rcases mul_eq_zero.mp hf with hb | hb
  · have hb' : (b : ℂ)=(a : ℂ)*(Circle.exp (2*Real.pi/3) : ℂ) := sub_eq_zero.mp hb
    refine Or.inl ⟨Circle.coe_injective hb',Circle.coe_injective ?_⟩
    change (c : ℂ)=(a : ℂ)*(Circle.exp (-(2*Real.pi/3)) : ℂ)
    rw [hb'] at h
    linear_combination h-(a : ℂ)*trine_phase_sum
  · have hb' : (b : ℂ)=(a : ℂ)*(Circle.exp (-(2*Real.pi/3)) : ℂ) := sub_eq_zero.mp hb
    refine Or.inr ⟨Circle.coe_injective hb',Circle.coe_injective ?_⟩
    change (c : ℂ)=(a : ℂ)*(Circle.exp (2*Real.pi/3) : ℂ)
    rw [hb'] at h
    linear_combination h-(a : ℂ)*trine_phase_sum

/-- The compact equator parameter agrees with the existing sphere-cylinder
coordinate at height zero. -/
theorem globalEquatorParam_eq_heightZero (u : Circle) :
    globalEquatorParam u=SphereCylinder.point ⟨0,by norm_num⟩ u := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [globalEquatorParam,equatorialLinearIsometry,
    SphereCylinder.point,SphereCylinder.vector,SphereCylinder.radius]

/-- The existing first clean circle in the concrete compact torus parameters. -/
theorem cleanCircleMap_eq_globalEquators (u : Circle) :
    cleanCircleMap u=(globalEquatorParam u,
      (globalEquatorParam (u*Circle.exp (2*Real.pi/3)),
        globalEquatorParam (u*Circle.exp (-(2*Real.pi/3))))) := by
  simp only [globalEquatorParam_eq_heightZero,cleanCircleMap]

/-- Every literal common boundary point lies on one of the two constructed
clean circles. -/
theorem globalIntersection_subset_cleanCircles :
    globalTrine ∩ globalEquators ⊆ cleanCircle ∪ otherCleanCircle := by
  rintro ⟨p₁,p₂,p₃⟩ ⟨ht,he⟩
  change (p₁ : Vec3) 2=0 ∧ (p₂ : Vec3) 2=0 ∧ (p₃ : Vec3) 2=0 at he
  have ha : p₁ ∈ range globalEquatorParam := by rw [range_globalEquatorParam]; exact he.1
  have hb : p₂ ∈ range globalEquatorParam := by rw [range_globalEquatorParam]; exact he.2.1
  have hc : p₃ ∈ range globalEquatorParam := by rw [range_globalEquatorParam]; exact he.2.2
  rcases ha with ⟨a,rfl⟩
  rcases hb with ⟨b,rfl⟩
  rcases hc with ⟨c,rfl⟩
  have hv := (trineMoment_eq_zero_iff _).mp ((trineMomentCoordinates_eq_zero_iff _).mp ht)
  have h : (a : ℂ)+(b : ℂ)+(c : ℂ)=0 := by
    apply Complex.ext
    · have h₀ := congrArg (fun x : Vec3 ↦ x 0) hv
      simpa [globalEquatorParam,equatorialLinearIsometry,add_assoc] using h₀
    · have h₁ := congrArg (fun x : Vec3 ↦ x 1) hv
      simpa [globalEquatorParam,equatorialLinearIsometry,add_assoc] using h₁
  rcases circle_triple_sum_zero_classification a b c h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨a,cleanCircleMap_eq_globalEquators a⟩
  · refine Or.inr ⟨cleanCircleMap a,⟨a,rfl⟩,?_⟩
    rw [cleanCircleMap_eq_globalEquators]
    rfl

/-- The entire global intersection is precisely the two clean circles. -/
theorem globalIntersection_eq_cleanCircles :
    globalTrine ∩ globalEquators=cleanCircle ∪ otherCleanCircle := by
  apply subset_antisymm globalIntersection_subset_cleanCircles
  intro p hp
  rcases hp with hp | ⟨y,hy,rfl⟩
  · rw [cleanCircle_eq_axis_range] at hp
    rcases hp with ⟨q,rfl⟩
    have h := axisPoint_boundaries q
    exact ⟨(trineMomentCoordinates_eq_zero_iff _).mpr h.1,h.2⟩
  · rw [cleanCircle_eq_axis_range] at hy
    rcases hy with ⟨q,rfl⟩
    have h := swapLast_boundaries _ (axisPoint_boundaries q)
    exact ⟨(trineMomentCoordinates_eq_zero_iff _).mpr h.1,h.2⟩

/-- The actual prescribed tube union contains every common boundary point. -/
theorem globalIntersection_subset_globalTubes :
    globalTrine ∩ globalEquators ⊆
      (globalTube : Set TrineProduct) ∪ swapLast '' (globalTube : Set TrineProduct) := by
  rw [globalIntersection_eq_cleanCircles]
  exact union_subset_union cleanCircle_subset_globalTube
    (image_mono cleanCircle_subset_globalTube)

/-- The smaller antipodally invariant model neighborhood also contains the
whole intersection, not merely the displayed arcs. -/
theorem globalIntersection_subset_antipodalModelNeighborhood :
    globalTrine ∩ globalEquators ⊆ antipodalModelNeighborhood := by
  rw [globalIntersection_eq_cleanCircles]
  exact cleanCircles_subset_antipodalModelNeighborhood

end JainFirst.Pairwise.TrineAmbient
