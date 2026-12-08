module

public import JainFirst.Unconditional.NativeStripConvergence.Mobius
import all JainFirst.Unconditional.Extraction.StripGauge
import all JainFirst.Floer.Disc

/-! Boundary preservation in the actual spherical source of a disc.
Three finite real Cayley test values imply preservation of the whole
boundary circle, in both directions, including the projective pole. -/

@[expose] public noncomputable section

open Complex Function Matrix Metric Set Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- The compactified real line in the projective source. -/
def extendedRealLine : Set (OnePoint ℂ) :=
  {z | z = OnePoint.infty ∨ ∃ t : ℝ, z = ((t : ℂ) : OnePoint ℂ)}

/-- The actual closed boundary circle of the disc in the spherical source. -/
def discSphereBoundary : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' discBoundary

theorem isClosed_discSphereBoundary : IsClosed discSphereBoundary := by
  exact ((isCompact_sphere (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed

private theorem real_coe_mem_extendedRealLine (t : ℝ) :
    ((t : ℂ) : OnePoint ℂ) ∈ extendedRealLine := Or.inr ⟨t,rfl⟩

private theorem infty_mem_extendedRealLine : OnePoint.infty ∈ extendedRealLine := Or.inl rfl

private theorem cayleyGL_formula {z : ℂ} :
    cayleyGL • (z : OnePoint ℂ) = if z+I = 0 then OnePoint.infty else
      ((((z-I)/(z+I) : ℂ)) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  change (if 1*z+I = 0 then OnePoint.infty else
    ((((1*z+(-I))/(1*z+I) : ℂ)) : OnePoint ℂ)) = _
  rw [one_mul,sub_eq_add_neg]

private theorem cayley_affine_normSq_iff {z : ℂ} (hz : z+I ≠ 0) :
    Complex.normSq ((z-I)/(z+I)) = 1 ↔ z.im = 0 := by
  have hn : Complex.normSq (z+I) ≠ 0 := by simpa using hz
  rw [map_div₀,div_eq_iff hn,one_mul]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.I_re,Complex.I_im,sub_zero,add_zero]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]
    norm_num

/-- The same Cayley transformation used for the retained unary gauges
identifies the actual disc boundary with the entire compactified real line. -/
theorem cayley_mem_discSphereBoundary_iff (p : OnePoint ℂ) :
    cayleyGL • p ∈ discSphereBoundary ↔ p ∈ extendedRealLine := by
  cases p with
  | infty =>
    refine ⟨fun _ ↦ infty_mem_extendedRealLine,fun _ ↦ ?_⟩
    rw [cayleyGL_smul_infty]
    exact ⟨1,by
      change (1 : ℂ) ∈ sphere 0 1
      simp,rfl⟩
  | coe z =>
    constructor
    · rintro ⟨w,hw,he⟩
      rw [cayleyGL_formula] at he
      split_ifs at he with hn
      · exact False.elim ((OnePoint.infty_ne_coe w) he.symm)
      have hwe := OnePoint.coe_injective he
      have hnorm : ‖(z-I)/(z+I)‖ = 1 := by
        rw [← hwe]
        exact mem_sphere_zero_iff_norm.1 hw
      have hsq : Complex.normSq ((z-I)/(z+I)) = 1 := by
        rw [Complex.normSq_eq_norm_sq,hnorm,one_pow]
      have him := (cayley_affine_normSq_iff hn).1 hsq
      refine Or.inr ⟨z.re,?_⟩
      congr 1
      simpa only [him,Complex.ofReal_zero,zero_mul,add_zero] using (Complex.re_add_im z).symm
    · rintro (h | ⟨t,ht⟩)
      · exact False.elim ((OnePoint.infty_ne_coe z) h.symm)
      have hz : z = (t : ℂ) := OnePoint.coe_injective ht
      have him : z.im = 0 := by simp [hz]
      have hn : z+I ≠ 0 := by
        intro h
        have hI := congrArg Complex.im h
        simp [him] at hI
      have hsq := (cayley_affine_normSq_iff hn).2 him
      refine ⟨(z-I)/(z+I),?_,?_⟩
      · apply mem_sphere_zero_iff_norm.2
        have hp : 0 ≤ ‖(z-I)/(z+I)‖ := norm_nonneg _
        rw [Complex.normSq_eq_norm_sq] at hsq
        nlinarith
      · rw [cayleyGL_formula,ite_eq_right hn]

/-- A matrix projectively real preserves the compactified real line in
both directions. The reverse tests the literal affine formula; it does
not infer surjectivity solely from forward inclusion of a closed circle. -/
theorem realMatrix_smul_mem_extendedRealLine_iff
    {h : GL (Fin 2) ℂ} {e : ℂ} {R : Fin 2 → Fin 2 → ℝ}
    (he : e ≠ 0) (hR : ∀ i j, h i j = R i j * e) (p : OnePoint ℂ) :
    h • p ∈ extendedRealLine ↔ p ∈ extendedRealLine := by
  have hdet := real_det_ne_zero hR
  cases p with
  | infty =>
    refine ⟨fun _ ↦ infty_mem_extendedRealLine,fun _ ↦ ?_⟩
    rw [smul_infty_real he hR]
    split_ifs
    · exact infty_mem_extendedRealLine
    · simpa only [Complex.ofReal_div] using real_coe_mem_extendedRealLine (R 0 0 / R 1 0)
  | coe z =>
    constructor
    · intro hz
      by_contra hNot
      have hIm : z.im ≠ 0 := by
        intro hi
        apply hNot
        refine Or.inr ⟨z.re,?_⟩
        congr 1
        simpa only [hi,Complex.ofReal_zero,zero_mul,add_zero] using (Complex.re_add_im z).symm
      rw [smul_coe_real he hR] at hz
      split_ifs at hz with hDen
      · have hzI := congrArg Complex.im hDen
        have hR10 : R 1 0 = 0 := by
          simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
            zero_mul,add_zero,Complex.zero_im] at hzI
          exact (mul_eq_zero.1 hzI).resolve_right hIm
        have hR11 : R 1 1 = 0 := by
          simpa [hR10] using hDen
        exact hdet (by simp [hR10,hR11])
      · rcases hz with hz | ⟨y,hy⟩
        · exact (OnePoint.infty_ne_coe _) hz.symm
        · have ha := OnePoint.coe_injective hy
          rw [div_eq_iff hDen] at ha
          have eIm := congrArg Complex.im ha
          have eRe := congrArg Complex.re ha
          simp only [Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
            Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,sub_zero] at eIm eRe
          have e₀ : (R 0 0 - y * R 1 0) * z.im = 0 := by linear_combination eIm
          have e₁ : R 0 0 = y * R 1 0 := sub_eq_zero.1
            ((mul_eq_zero.1 e₀).resolve_right hIm)
          have e₂ : R 0 1 = y * R 1 1 := by rw [e₁] at eRe; linear_combination eRe
          exact hdet (by rw [e₁,e₂]; ring)
    · rintro (h | ⟨t,ht⟩)
      · exact False.elim ((OnePoint.infty_ne_coe z) h.symm)
      have hz : z = (t : ℂ) := OnePoint.coe_injective ht
      rw [hz,smul_coe_real he hR]
      split_ifs
      · exact infty_mem_extendedRealLine
      · simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div] using
          real_coe_mem_extendedRealLine ((R 0 0*t+R 0 1)/(R 1 0*t+R 1 1))

/-- Three exact finite real Cayley tests are sufficient for the actual
spherical gauge to preserve the whole unit boundary. -/
theorem boundary_membership_iff_of_three_real_cayley_tests
    (g : GL (Fin 2) ℂ) {x₁ x₂ x₃ : ℝ}
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (h₁ : ∃ y : ℝ, (cayleyGL⁻¹*g*cayleyGL) • ((x₁:ℂ) : OnePoint ℂ) = ((y:ℂ) : OnePoint ℂ))
    (h₂ : ∃ y : ℝ, (cayleyGL⁻¹*g*cayleyGL) • ((x₂:ℂ) : OnePoint ℂ) = ((y:ℂ) : OnePoint ℂ))
    (h₃ : ∃ y : ℝ, (cayleyGL⁻¹*g*cayleyGL) • ((x₃:ℂ) : OnePoint ℂ) = ((y:ℂ) : OnePoint ℂ))
    (p : OnePoint ℂ) : g • p ∈ discSphereBoundary ↔ p ∈ discSphereBoundary := by
  obtain ⟨e,R,he,hR⟩ := exists_real_matrix h₁₂ h₁₃ h₂₃ h₁ h₂ h₃
  have hp := realMatrix_smul_mem_extendedRealLine_iff he hR (cayleyGL⁻¹ • p)
  rw [mul_smul,mul_smul,smul_inv_smul] at hp
  simpa only [← cayley_mem_discSphereBoundary_iff,smul_inv_smul] using hp

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.boundary_membership_iff_of_three_real_cayley_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.boundary_membership_iff_of_three_real_cayley_tests
