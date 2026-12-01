module

public import JainFirst.TorusLaurentComparison
public import JainFirst.FiniteContractionCorrection
public import TauCeti.Algebra.Homology.SquareZero
import all JainFirst.AInfinityCohomology

/-! # The matrix comparison for a pair of finite source twists -/

@[expose] public noncomputable section
namespace JainFirst
open LaurentCorners
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k O R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  {Q : ParityLinearQuiver.{0,0,0} k O} (C : AInfinityCategory Q) (X : Bool → O)

abbrev matrixHomDifferential {m n : ℕ} (b : Mat n n R) (a : Mat m m R) :=
  (dLinear b a).restrictScalars k

/-- Only the four unary chain maps and a primitive for their binary defect on
cycles are required. The finite filtration gives a nilpotent contraction defect
on each actual mapping cone. -/
structure DirectTwistMatrices (w : R) where
  rank : Bool → ℕ
  d : ∀ i, Mat (rank i) (rank i) R
  curvature : ∀ i, d i * d i = w • 1
  L : ∀ i j, Q.hom (X i) (X j) →ₗ[k] Mat (rank j) (rank i) R
  chain : ∀ i j, L i j ∘ₗ C.m.differential (X i) (X j) =
    matrixHomDifferential (k := k) (d j) (d i) ∘ₗ L i j
  cone : ∀ i j, let δ := LinearMap.mappingCone (C.m.differential (X i) (X j))
                    (matrixHomDifferential (k := k) (d j) (d i)) (L i j)
                  ∃ h r, (1 - (δ*h + h*δ))^r = 0
  binary : ∀ i j l (f : C.Cycles (X i) (X j)) (g : C.Cycles (X j) (X l)),
    Homologous (d l) (d i) (L i l (C.m.comp (X i) (X j) (X l) f g)) (L j l g * L i j f)

variable {C X} {w : R} (M : DirectTwistMatrices C X w)
abbrev DirectTwistMatrices.homDifferential (i j : Bool) := matrixHomDifferential (k := k) (M.d j) (M.d i)

theorem DirectTwistMatrices.homDifferential_sq (i j : Bool) : M.homDifferential i j ∘ₗ M.homDifferential i j = 0 :=
  LinearMap.ext (differential_sq (M.curvature j) (M.curvature i))

/-- The finite correction makes each of the four unary maps a cohomology isomorphism. -/
theorem DirectTwistMatrices.bijective (i j : Bool) :
    Function.Bijective (LinearMap.homologyMap (M.L i j) (C.differential_sq _ _)
      (M.homDifferential_sq i j) (M.chain i j)) := by
  let d := LinearMap.mappingCone (C.m.differential (X i) (X j)) (M.homDifferential i j) (M.L i j)
  obtain ⟨h,r,defect⟩ := M.cone i j
  have hd : d * d = 0 := LinearMap.mappingCone_comp_self _ (C.differential_sq _ _)
    (M.homDifferential_sq i j) (M.chain i j)
  have corrected := FiniteContractionCorrection.corrected_contraction hd (h := h) r defect
  apply (LinearMap.ker_le_range_mappingCone_iff _ _ _ _).mp
  intro x hx
  let H := h * ∑ a ∈ Finset.range r, (1 - (d*h + h*d))^a
  refine ⟨H x, ?_⟩
  have dx : d x = 0 := hx
  have eqn := DFunLike.congr_fun (show d*H + H*d = 1 from corrected) x
  simpa only [LinearMap.add_apply, mul_apply_eq_comp, dx, map_zero, add_zero,
    one_apply_eq_self] using eqn

/-- Reading closed matrices through the inverse unary comparison respects
composition by the binary homotopy. -/
def DirectTwistMatrices.presentation : FiniteMatrixPresentation C X w := by
  let E i j := LinearEquiv.ofBijective _ (M.bijective i j)
  let cls i j (x : Mat (M.rank j) (M.rank i) R) (hx : Closed (M.d j) (M.d i) x) :=
    (M.homDifferential i j).homologyπ (M.homDifferential_sq i j) ⟨x,hx⟩
  have eqc i j x y hx hy : cls i j x hx = cls i j y hy ↔ Homologous (M.d j) (M.d i) x y := by
    simp only [cls, LinearMap.homologyπ_apply, Submodule.Quotient.eq]
    rfl
  have lc i j (f : C.Cycles (X i) (X j)) : Closed (M.d j) (M.d i) (M.L i j f) :=
    LinearMap.map_mem_ker_of_comp_eq (M.L i j) (M.chain i j) f.2
  have forward i j (f : C.Cycles (X i) (X j)) :
      E i j (C.cohomologyClass _ _ f) = cls i j (M.L i j f) (lc i j f) := by
    simp only [E, LinearEquiv.ofBijective_apply, AInfinityCategory.cohomologyClass, cls,
      LinearMap.homologyπ_apply, LinearMap.homologyMap_mk]
  refine { rank := M.rank, d := M.d, curvature := M.curvature,
           read := fun i j x hx => (E i j).symm (cls i j x hx),
           onto := ?_, equal := ?_, zero := ?_, product := ?_ }
  · intro i j c
    obtain ⟨f,rfl⟩ := C.cohomologyClass_surjective _ _ c
    exact ⟨_, lc i j f, (congrArg (E i j).symm (forward i j f).symm).trans
      ((E i j).symm_apply_apply _)⟩
  · intro i j x y hx hy
    exact (E i j).symm.injective.eq_iff.trans (eqc i j x y hx hy)
  · intro i j x hx
    rw [EmbeddingLike.map_eq_zero_iff]
    exact (M.homDifferential i j).homologyπ_eq_zero_iff (M.homDifferential_sq i j) ⟨x,hx⟩
  · intro i j l x y hx hy hxy
    obtain ⟨f,hf⟩ := C.cohomologyClass_surjective _ _ ((E i j).symm (cls i j x hx))
    obtain ⟨g,hg⟩ := C.cohomologyClass_surjective _ _ ((E j l).symm (cls j l y hy))
    have rx := (eqc i j _ _ (lc i j f) hx).mp ((forward i j f).symm.trans
      ((congrArg (E i j) hf).trans ((E i j).apply_symm_apply _)))
    have ry := (eqc j l _ _ (lc j l g) hy).mp ((forward j l g).symm.trans
      ((congrArg (E j l) hg).trans ((E j l).apply_symm_apply _)))
    rw [← hf, ← hg, C.cohomologyComp_class]
    apply (E i l).injective
    rw [LinearEquiv.apply_symm_apply, forward]
    apply (eqc i l _ _ _ _).mpr
    apply homologous_symm
    rw [C.coe_cyclesComp]
    exact homologous_trans (M.binary i j l f g) (homologous_mul ry rx hy (lc i j f))

end JainFirst
