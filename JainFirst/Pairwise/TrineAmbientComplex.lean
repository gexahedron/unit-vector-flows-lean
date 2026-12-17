module

public import JainFirst.Pairwise.TrineAmbientHamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction

@[expose] public section

/-! Actual smooth compatible structures and Hamiltonian Floer data on the
native pair-chart targets, constructed by the pinned diffeomorphism pullback. -/

noncomputable section
open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The standard complex structure on the exact six-coordinate model. -/
def fullLinearJ : AlmostComplexStructure Space where
  toLinearMap :=
    { toFun := fun v ↦ ((-v.1.2,v.1.1),((-v.2.1.2,v.2.1.1),(-v.2.2.2,v.2.2.1)))
      map_add' := by intro v w; ext <;> simp [add_comm]
      map_smul' := by intro c v; ext <;> simp }
  square_neg := by ext <;> simp

@[simp] theorem fullLinearJ_apply (v : Space) :
    fullLinearJ v = ((-v.1.2,v.1.1),((-v.2.1.2,v.2.1.1),(-v.2.2.2,v.2.2.1))) := rfl

theorem fullLinearJ_invariant (v w : Space) : area (fullLinearJ v) (fullLinearJ w)=area v w := by
  simp only [fullLinearJ_apply, area]
  ring

theorem fullLinearJ_positive (v : Space) (hv : v ≠ 0) : 0 < area v (fullLinearJ v) := by
  simp only [fullLinearJ_apply, area]
  have h₁ := sq_nonneg v.1.1
  have h₂ := sq_nonneg v.1.2
  have h₃ := sq_nonneg v.2.1.1
  have h₄ := sq_nonneg v.2.1.2
  have h₅ := sq_nonneg v.2.2.1
  have h₆ := sq_nonneg v.2.2.2
  by_contra h
  apply hv
  apply Prod.ext
  · apply Prod.ext <;> dsimp <;> nlinarith
  · apply Prod.ext <;> apply Prod.ext <;> dsimp <;> nlinarith

/-- The pair chart on any one-turn-short common-angle interval. -/
def pairChart (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  (branchChart lo hi hlen).restrOpen pairDomain pairDomain.isOpen

@[simp] theorem pairChart_apply (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) (z : ambientDomain) :
    pairChart lo hi hlen z=ambientMap z := by
  simp only [pairChart, PartialDiffeomorph.coe_restrOpen, branchChart_apply]

def pairSource (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) : Opens ambientDomain :=
  ⟨(pairChart lo hi hlen).source,(pairChart lo hi hlen).open_source⟩

def pairTarget (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) : Opens TrineProduct :=
  ⟨(pairChart lo hi hlen).target,(pairChart lo hi hlen).open_target⟩

/-- The genuine native diffeomorphism supplied by the already constructed chart. -/
def pairEquiv (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    pairSource lo hi hlen ≃ₘ⟮IS,I₃⟯ pairTarget lo hi hlen :=
  (pairChart lo hi hlen).toDiffeomorphSourceTarget

theorem pairEquiv_apply_coe (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (z : pairSource lo hi hlen) :
    (pairEquiv lo hi hlen z : TrineProduct)=ambientMap z.val := by
  exact ((pairChart lo hi hlen).toDiffeomorphSourceTarget_apply_coe z).trans
    (pairChart_apply lo hi hlen z.val)

theorem pairEquiv_derivative (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (z : pairSource lo hi hlen) (v : TangentSpace IS z) :
    mfderiv IS I₃ (pairEquiv lo hi hlen) z v = mfderiv IS I₃ ambientMap z.val v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply]
  have he : (Subtype.val : pairTarget lo hi hlen → TrineProduct) ∘ pairEquiv lo hi hlen =
      ambientMap ∘ (Subtype.val : pairSource lo hi hlen → ambientDomain) :=
    funext (pairEquiv_apply_coe lo hi hlen)
  rw [he, Manifold.mfderiv_comp_subtype_val_apply]

/-- Restriction of the standard smooth structure to the actual chart source. -/
def pairSourceJ (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    ContMDiffAlmostComplexStructure IS ⊤ (pairSource lo hi hlen) :=
  ((fullLinearJ.constSmooth.toContMDiff ⊤).restrictOpen ambientDomain).restrictOpen
    (pairSource lo hi hlen)

theorem pairSourceJ_apply (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (z : pairSource lo hi hlen) (v : TangentSpace IS z) :
    pairSourceJ lo hi hlen z v=fullLinearJ v := by
  simp only [pairSourceJ, ContMDiffAlmostComplexStructure.restrictOpen_apply,
    Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_symm_apply,
    SmoothAlmostComplexStructure.toContMDiff_apply, AlmostComplexStructure.constSmooth_apply]

/-- The native smooth complex structure on the actual sphere-chart target. -/
def pairTargetJ (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    ContMDiffAlmostComplexStructure I₃ ⊤ (pairTarget lo hi hlen) :=
  ContMDiffAlmostComplexStructure.pullback (pairEquiv lo hi hlen).symm
    (pairSourceJ lo hi hlen) (by simp)

/-- The native chart derivative intertwines the actual target structure with
the standard six-dimensional complex structure. -/
theorem pairTargetJ_transport (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (z : pairSource lo hi hlen) (v : TangentSpace IS z) :
    pairTargetJ lo hi hlen (pairEquiv lo hi hlen z)
      (mfderiv IS I₃ (pairEquiv lo hi hlen) z v) =
    mfderiv IS I₃ (pairEquiv lo hi hlen) z (fullLinearJ v) := by
  apply ((pairEquiv lo hi hlen).symm.isInvertible_mfderiv (by simp)).injective
  rw [pairTargetJ, ContMDiffAlmostComplexStructure.mfderiv_pullback_apply,
    Diffeomorph.mfderiv_symm_apply_mfderiv_apply,
    Diffeomorph.mfderiv_symm_apply_mfderiv_apply, Diffeomorph.symm_apply_apply,
    pairSourceJ_apply] <;> simp

/-- The actual native sphere form restricted to the chart target. -/
def pairTargetForm (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    SmoothTwoForm I₃ (pairTarget lo hi hlen) :=
  SmoothForm.mpullback (Subtype.val : pairTarget lo hi hlen → TrineProduct)
    contMDiff_subtype_val trineProductForm

theorem pairTargetForm_eval (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (y : pairTarget lo hi hlen) (v w : TangentSpace I₃ y) :
    (show ℝ from (pairTargetForm lo hi hlen).eval₂ y v w) =
      (show ℝ from trineProductForm.eval₂ y.val v w) := by
  rw [pairTargetForm, SmoothForm.eval₂_mpullback]
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply]

theorem pairEquiv_area (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (z : pairSource lo hi hlen) (v w : TangentSpace IS z) :
    (show ℝ from (pairTargetForm lo hi hlen).eval₂ (pairEquiv lo hi hlen z)
      (mfderiv IS I₃ (pairEquiv lo hi hlen) z v)
      (mfderiv IS I₃ (pairEquiv lo hi hlen) z w)) = area v w := by
  rw [pairTargetForm_eval, pairEquiv_apply_coe, pairEquiv_derivative, pairEquiv_derivative]
  exact ambientMap_area z.val v w

theorem pairTargetJ_tame (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (y : pairTarget lo hi hlen) (w : TangentSpace I₃ y) (hw : w ≠ 0) :
    0 < (pairTargetForm lo hi hlen).eval₂ y w (pairTargetJ lo hi hlen y w) := by
  obtain ⟨z,rfl⟩ := (pairEquiv lo hi hlen).surjective y
  simp only [Diffeomorph.coe_toEquiv] at *
  obtain ⟨v,rfl⟩ := ((pairEquiv lo hi hlen).isInvertible_mfderiv (by simp)).surjective w
  have hv : v ≠ 0 := by intro h; exact hw (by rw [h,map_zero])
  have hj : (pairTargetJ lo hi hlen).toEndomorphism (pairEquiv lo hi hlen z)
      (mfderiv IS I₃ (pairEquiv lo hi hlen) z v) =
      mfderiv IS I₃ (pairEquiv lo hi hlen) z (fullLinearJ v) :=
    pairTargetJ_transport lo hi hlen z v
  rw [hj]
  exact (fullLinearJ_positive v hv).trans_eq
    (pairEquiv_area lo hi hlen z v (fullLinearJ v)).symm

theorem pairTargetJ_invariant (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (y : pairTarget lo hi hlen) (v w : TangentSpace I₃ y) :
    (pairTargetForm lo hi hlen).eval₂ y (pairTargetJ lo hi hlen y v)
      (pairTargetJ lo hi hlen y w) = (pairTargetForm lo hi hlen).eval₂ y v w := by
  obtain ⟨z,rfl⟩ := (pairEquiv lo hi hlen).surjective y
  simp only [Diffeomorph.coe_toEquiv] at *
  obtain ⟨a,rfl⟩ := ((pairEquiv lo hi hlen).isInvertible_mfderiv (by simp)).surjective v
  obtain ⟨b,rfl⟩ := ((pairEquiv lo hi hlen).isInvertible_mfderiv (by simp)).surjective w
  have hj (v : TangentSpace IS z) :
      (pairTargetJ lo hi hlen).toEndomorphism (pairEquiv lo hi hlen z)
        (mfderiv IS I₃ (pairEquiv lo hi hlen) z v) =
        mfderiv IS I₃ (pairEquiv lo hi hlen) z (fullLinearJ v) :=
    pairTargetJ_transport lo hi hlen z v
  rw [hj a, hj b]
  exact (pairEquiv_area lo hi hlen z (fullLinearJ a) (fullLinearJ b)).trans
    ((fullLinearJ_invariant a b).trans (pairEquiv_area lo hi hlen z a b).symm)

theorem pairTarget_mem_hamiltonianDomain (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (y : pairTarget lo hi hlen) : y.val ∈ hamiltonianDomain := by
  obtain ⟨z,rfl⟩ := (pairEquiv lo hi hlen).surjective y
  simp only [Diffeomorph.coe_toEquiv]
  rw [pairEquiv_apply_coe]
  exact ambientMap_mem_hamiltonianDomain z.val

/-- Actual native Floer data on each sphere-valued chart target. -/
def pairTargetData (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) (ε : ℝ) :
    Floer.StripData (pairTargetForm lo hi hlen) where
  hamiltonian := ⟨fun z ↦ ambientHamiltonian ε z.2.val, by
    have hH : ContMDiff I₃ 𝓘(ℝ) ∞
        (fun y : pairTarget lo hi hlen ↦ ambientHamiltonian ε y.val) := by
      intro y
      exact (contMDiffAt_ambientHamiltonian ε y.val
        (pairTarget_mem_hamiltonianDomain lo hi hlen y)).comp y contMDiff_subtype_val.contMDiffAt
    exact hH.comp contMDiff_snd⟩
  complexStructure := ContMDiffAlmostComplexStructureFamily.const (pairTargetJ lo hi hlen)
  tame := by
    intro t y v hv
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const]
    exact pairTargetJ_tame lo hi hlen y v hv
  invariant := by
    intro t y v w
    rw [← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ← ContMDiffAlmostComplexStructureFamily.freeze_apply,
      ContMDiffAlmostComplexStructureFamily.freeze_const]
    exact pairTargetJ_invariant lo hi hlen y v w

theorem pairTargetForm_nondegenerate (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi) :
    (pairTargetForm lo hi hlen).IsNondegenerate :=
  ambientForm_nondegenerate.isNondegenerate_mpullback_of_isLocalDiffeomorph
    (isLocalDiffeomorph_subtype_val (I := I₃) (n := ∞))

/-- Restriction to the actual open chart target does not alter the native
Hamiltonian vector field under the canonical tangent identification. -/
theorem pairTargetHamiltonian_field (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (ε : ℝ) (y : pairTarget lo hi hlen) :
    (pairTargetForm lo hi hlen).hamiltonianVectorField
      (fun p ↦ ambientHamiltonian ε p.val) y =
    trineProductForm.hamiltonianVectorField (ambientHamiltonian ε) y.val := by
  have hn := (pairTargetForm_nondegenerate lo hi hlen).mfderiv_hamiltonianVectorField_comp
    ambientForm_nondegenerate contMDiff_subtype_val rfl
    ((isLocalDiffeomorph_subtype_val (I := I₃) (n := ∞) y).isInvertible_mfderiv
      (by simp)).surjective
    ((contMDiffAt_ambientHamiltonian ε y.val
      (pairTarget_mem_hamiltonianDomain lo hi hlen y)).mdifferentiableAt (by simp))
  simp only [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    Manifold.tangentSpaceOpenEquiv_apply] at hn
  exact hn

/-- Actual Hamiltonian-vector transport for the constructed native local data. -/
theorem pairTargetHamiltonian_transport (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (ε : ℝ) (z : pairSource lo hi hlen) :
    (pairTargetForm lo hi hlen).hamiltonianVectorField
      (fun p ↦ ambientHamiltonian ε p.val) (pairEquiv lo hi hlen z) =
      mfderiv IS I₃ (pairEquiv lo hi hlen) z (balancedVector ε z.val.val) := by
  rw [pairTargetHamiltonian_field, pairEquiv_apply_coe, pairEquiv_derivative]
  exact ambientHamiltonian_vectorField ε z.val

/-- The native Floer residual is exactly the derivative of the balanced
residual. All data here are the constructed sphere target data. -/
theorem pairTarget_residual (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (ε : ℝ) (z : pairSource lo hi hlen) (a b : Space) :
    mfderiv IS I₃ (pairEquiv lo hi hlen) z a +
      pairTargetJ lo hi hlen (pairEquiv lo hi hlen z)
        (mfderiv IS I₃ (pairEquiv lo hi hlen) z b -
          (pairTargetForm lo hi hlen).hamiltonianVectorField
            (fun p ↦ ambientHamiltonian ε p.val) (pairEquiv lo hi hlen z)) =
      mfderiv IS I₃ (pairEquiv lo hi hlen) z
        (a + fullLinearJ (b-balancedVector ε z.val.val)) := by
  rw [pairTargetHamiltonian_transport, ← map_sub,
    pairTargetJ_transport, map_add]

/-- The perturbed native area density is preserved by the same actual data. -/
theorem pairTarget_density (lo hi : ℝ) (hlen : hi-lo < 2*Real.pi)
    (ε : ℝ) (z : pairSource lo hi hlen) (a b : Space) :
    (show ℝ from (pairTargetForm lo hi hlen).eval₂ (pairEquiv lo hi hlen z)
      (mfderiv IS I₃ (pairEquiv lo hi hlen) z a)
      (mfderiv IS I₃ (pairEquiv lo hi hlen) z b -
        (pairTargetForm lo hi hlen).hamiltonianVectorField
          (fun p ↦ ambientHamiltonian ε p.val) (pairEquiv lo hi hlen z))) =
      area a (b-balancedVector ε z.val.val) := by
  rw [pairTargetHamiltonian_transport, ← map_sub]
  exact pairEquiv_area lo hi hlen z a (b-balancedVector ε z.val.val)

end JainFirst.Pairwise.TrineAmbient
