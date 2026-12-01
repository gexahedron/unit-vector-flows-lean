module

public import JainFirst.RelativeEvaluationCore
public import TauCeti.AlgebraicTopology.Singular.Contractible
import all JainFirst.RelativeEvaluationCore
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Uniqueness from the boundary in a labelled mapping cone

If the source complex is exact in degree one and the ambient complex is exact in degree two,
the mapping cone is exact in degree two. Thus its degree-two chains modulo boundaries inject
into degree-one chains. This is the algebraic uniqueness argument for a disc with contractible
labelled side arcs; it does not identify the geometric change of compactified source.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function
open HomologicalComplex HomologicalComplex.homotopyCofiber TauCeti

namespace JainFirst.Floer

private theorem exists_boundary_of_exactAt {K : ChainComplex (ModuleCat ℤ) ℕ}
    {n : ℕ} (hK : K.ExactAt (n + 1)) (c : K.X (n + 1)) (hc : K.d (n + 1) n c = 0) :
    ∃ b : K.X (n + 2), K.d (n + 2) (n + 1) b = c := by
  rw [K.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hK
  exact hK c hc

private theorem cone_d_sub {A B : ChainComplex (ModuleCat ℤ) ℕ} (f : A ⟶ B)
    (c : B.X 3) (l : A.X 2) :
    (homotopyCofiber f).d 3 2 (inrX f 3 c - inlX f 2 3 rfl l) =
      inrX f 2 (B.d 3 2 c - f.f 2 l) + inlX f 1 2 rfl (A.d 2 1 l) := by
  change d f 3 2 (inrX f 3 c - inlX f 2 3 rfl l) = _
  rw [map_sub, ← ModuleCat.comp_apply (inrX f 3),
    ← ModuleCat.comp_apply (inlX f 2 3 rfl), inrX_d, inlX_d f 3 2 1 rfl rfl]
  change inrX f 2 (B.d 3 2 c) -
    (-inlX f 1 2 rfl (A.d 2 1 l) + inrX f 2 (f.f 2 l)) = _
  rw [map_sub]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- A mapping cone is exact in degree two if its source is exact in degree one and its
ambient complex is exact in degree two. -/
theorem exactAt_two_homotopyCofiber {A B : ChainComplex (ModuleCat ℤ) ℕ} (f : A ⟶ B)
    (hA : A.ExactAt 1) (hB : B.ExactAt 2) : (homotopyCofiber f).ExactAt 2 := by
  rw [(homotopyCofiber f).exactAt_iff' 3 2 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change (homotopyCofiber f).d 2 1 x = 0 at hx
  change ∃ y, (homotopyCofiber f).d 3 2 y = x
  let a := fstX f 2 1 rfl x
  let b := sndX f 2 x
  have ha : A.d 1 0 a = 0 := by
    have h := congrArg (fstX f 1 0 rfl) hx
    change fstX f 1 0 rfl (d f 2 1 x) = _ at h
    rw [← ModuleCat.comp_apply, d_fstX f 2 1 0 rfl rfl] at h
    have h' : -(A.d 1 0 a) = 0 := by
      simpa only [ModuleCat.hom_neg, ModuleCat.comp_apply, LinearMap.neg_apply, map_zero] using h
    exact neg_eq_zero.mp h'
  obtain ⟨l, hl⟩ := exists_boundary_of_exactAt hA a ha
  have hb : f.f 1 a + B.d 2 1 b = 0 := by
    have h := congrArg (sndX f 1) hx
    change sndX f 1 (d f 2 1 x) = _ at h
    rw [← ModuleCat.comp_apply, d_sndX f 2 1 rfl] at h
    simpa only [ModuleCat.hom_add, ModuleCat.comp_apply, LinearMap.add_apply, map_zero] using h
  have hcycle : B.d 2 1 (b + f.f 2 l) = 0 := by
    rw [map_add]
    have hcomm := ConcreteCategory.congr_hom (f.comm 2 1) l
    change B.d 2 1 (f.f 2 l) = f.f 1 (A.d 2 1 l) at hcomm
    rw [hcomm, hl, add_comm]
    exact hb
  obtain ⟨c, hc⟩ := exists_boundary_of_exactAt hB (b + f.f 2 l) hcycle
  refine ⟨inrX f 3 c - inlX f 2 3 rfl l, ?_⟩
  rw [cone_d_sub, hc, hl, add_sub_cancel_right]
  have hsplit : fstX f 2 1 rfl ≫ inlX f 1 2 rfl + sndX f 2 ≫ inrX f 2 = 𝟙 _ := by
    apply ext_to_X f 2 1 rfl <;>
      simp only [Preadditive.add_comp, Category.assoc, inlX_fstX, inrX_fstX, inlX_sndX,
        inrX_sndX, Category.comp_id, comp_zero, add_zero, zero_add, Category.id_comp]
  have h := ConcreteCategory.congr_hom hsplit x
  change inlX f 1 2 rfl a + inrX f 2 b = x at h
  rw [add_comm]
  exact h

/-- The end boundary of a labelled polygon class is injective whenever the labelled
complex is exact in degree one and the ambient complex is exact in degree two. -/
theorem polygonClass_boundary_injective {ι : Type} {X : TopCat.{0}} (L : ι → Set X)
    (hL : (labelledChains X L).ExactAt 1)
    (hX : (SSet.chainComplex (TopCat.toSSet.obj X) (ModuleCat.of ℤ ℤ)).ExactAt 2) :
    Injective (PolygonClass.boundary L) := by
  have h := exactAt_two_homotopyCofiber (labelledInclusion X L) hL hX
  let K := polygonComplex X L
  have hs : (K.sc' 3 2 1).Exact :=
    (K.exactAt_iff' 3 2 1 (by simp) (by simp)).mp h
  have : Mono (K.sc' 3 2 1).fromOpcycles := hs.mono_fromOpcycles
  let e := K.opcyclesIsoSc' 3 2 1 (by simp) (by simp)
  have he : e.inv ≫ K.fromOpcycles 2 1 = (K.sc' 3 2 1).fromOpcycles :=
    K.opcyclesIsoSc'_inv_fromOpcycles 3 2 1 (by simp) (by simp)
  have hfac : K.fromOpcycles 2 1 = e.hom ≫ (K.sc' 3 2 1).fromOpcycles := by
    rw [← he, e.hom_inv_id_assoc]
  change Injective (K.fromOpcycles 2 1)
  rw [hfac]
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

/-- A finite coproduct of complexes exact at a given degree is exact at that degree. -/
theorem exactAt_coproduct {ι : Type} [Finite ι]
    (K : ι → ChainComplex (ModuleCat ℤ) ℕ) (n : ℕ) (hK : ∀ j, (K j).ExactAt n) :
    (∐ K).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have hc := isColimitOfPreserves (homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n)
    (colimit.isColimit (Discrete.functor K))
  apply hc.hom_ext
  rintro ⟨j⟩
  simp only [comp_zero]
  exact (hK j).isZero_homology.eq_of_src _ _

/-- Contractible ambient and labelled spaces make the labelled degree-two class uniquely
determined by its end boundary. Labels may repeat or intersect. -/
theorem polygonClass_boundary_injective_of_contractibleSpace {ι : Type} [Finite ι]
    {X : TopCat.{0}} [ContractibleSpace X] (L : ι → Set X)
    [∀ j, ContractibleSpace (L j)] : Injective (PolygonClass.boundary L) := by
  apply polygonClass_boundary_injective L
  · apply exactAt_coproduct
    intro j
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      (TopCat.of (L j)) (by decide : 1 ≠ 0)
  · rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      X (by decide : 2 ≠ 0)

end JainFirst.Floer
