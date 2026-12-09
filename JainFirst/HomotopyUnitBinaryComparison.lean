module

public import JainFirst.HomotopyUnitQuiver
public import Mathlib.LinearAlgebra.BilinearMap
import all JainFirst.HomotopyUnitQuiver
import all JainFirst.HomotopyUnitPair
import all JainFirst.CurvedAInfinity

/-!
# The binary component of the reverse unit-pair comparison

For any A∞ structure on the unit-pair quiver whose unary operation is the
specified differential and whose old binary operation is retained, the tensor
trick constructs the reverse comparison's binary component. Its unary component
is the unit-pair projection. The binary functor equation and parity are proved.
Inputs use the project's path order: `reverseSecond a b` is `F₂(b,a)` in
FK6 order. In characteristic two the tensor homotopy has no Koszul signs.
Higher components of the reverse comparison are not constructed here.
-/

public noncomputable section

open TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.BinaryContraction

universe uK uM uN uP uH uJ

variable {K : Type uK} [CommRing K] [CharP K 2]
  {M : Type uM} [AddCommGroup M] [Module K M]
  {N : Type uN} [AddCommGroup N] [Module K N]
  {P : Type uP} [AddCommGroup P] [Module K P]
  {H : Type uH} [AddCommGroup H] [Module K H]
  {J : Type uJ} [AddCommGroup J] [Module K J]
  {dM : Module.End K M} {dN : Module.End K N}
  {dH : Module.End K H} {dJ : Module.End K J}
  (c : LinearSpecialContraction dM dH) (e : LinearSpecialContraction dN dJ)

include K in
private theorem double_zero (x : P) : x + x = 0 := by
  rw [← two_smul K x, CharTwo.two_eq_zero (R := K), zero_smul]

/-- Precompose a bilinear defect by the two-letter tensor contraction homotopy. -/
def homotopy (B : M →ₗ[K] N →ₗ[K] P) : M →ₗ[K] N →ₗ[K] P :=
  B.compl₁₂ c.homotopy LinearMap.id +
    B.compl₁₂ (c.incl ∘ₗ c.proj) e.homotopy

/-- A bilinear chain map vanishing on pairs from the retract is null-homotopic,
with the explicit two-letter tensor homotopy. -/
theorem homotopy_equation (B : M →ₗ[K] N →ₗ[K] P) (dP : Module.End K P)
    (hchain : ∀ x y, dP (B x y) = B (dM x) y + B x (dN y))
    (hzero : ∀ x y, B (c.incl (c.proj x)) (e.incl (e.proj y)) = 0) (x : M) (y : N) :
    dP (homotopy c e B x y) + homotopy c e B (dM x) y +
      homotopy c e B x (dN y) = B x y := by
  have hc : dM (c.homotopy x) + c.homotopy (dM x) = x - c.incl (c.proj x) :=
    LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM x
  have he : dN (e.homotopy y) + e.homotopy (dN y) = y - e.incl (e.proj y) :=
    LinearMap.congr_fun e.dM_comp_homotopy_add_homotopy_comp_dM y
  have hproj : dM (c.incl (c.proj x)) = c.incl (c.proj (dM x)) := by simp
  calc
    _ = B (dM (c.homotopy x) + c.homotopy (dM x)) y +
        B (c.incl (c.proj x)) (dN (e.homotopy y) + e.homotopy (dN y)) +
        (B (c.homotopy x) (dN y) + B (c.homotopy x) (dN y)) +
        (B (c.incl (c.proj (dM x))) (e.homotopy y) +
          B (c.incl (c.proj (dM x))) (e.homotopy y)) := by
      simp only [homotopy, LinearMap.add_apply, LinearMap.compl₁₂_apply,
        LinearMap.id_apply, LinearMap.comp_apply, map_add, hchain, hproj]
      abel
    _ = B (dM (c.homotopy x) + c.homotopy (dM x)) y +
        B (c.incl (c.proj x)) (dN (e.homotopy y) + e.homotopy (dN y)) := by
      rw [double_zero (K := K), double_zero (K := K), add_zero, add_zero]
    _ = B x y := by
      rw [hc, he, map_sub, LinearMap.sub_apply, map_sub, hzero]
      abel

end JainFirst.BinaryContraction

namespace JainFirst.AInfinityCategory.HomotopyUnitExtension

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits) (Cp : AInfinityCategory (quiver C))
  (hd : ∀ X Y, Cp.m.differential X Y = unary C U X Y)
  (hbinary : ∀ X Y Z (a : Q.hom X Y) (b : Q.hom Y Z),
    includeHom C X Z (C.m.comp X Y Z a b) =
      Cp.m.comp X Y Z (includeHom C X Y a) (includeHom C Y Z b))

/-- The failure of the raw projection to preserve the extended binary operation. -/
def projectionBinaryDefect (X Y Z : O) :
    (quiver C).hom X Y →ₗ[K] (quiver C).hom Y Z →ₗ[K] Q.hom X Z :=
  (Cp.m.comp X Y Z).compr₂ (projectHom C U X Z) -
    (C.m.comp X Y Z).compl₁₂ (projectHom C U X Y) (projectHom C U Y Z)

include hd in
private theorem projectionBinaryDefect_chain (X Y Z : O)
    (a : (quiver C).hom X Y) (b : (quiver C).hom Y Z) :
    C.m.differential X Z (projectionBinaryDefect C U Cp X Y Z a b) =
      projectionBinaryDefect C U Cp X Y Z (unary C U X Y a) b +
        projectionBinaryDefect C U Cp X Y Z a (unary C U Y Z b) := by
  have hp (A B : O) (x : (quiver C).hom A B) :
      C.m.differential A B (projectHom C U A B x) =
        projectHom C U A B (Cp.m.differential A B x) := by
    rw [hd]
    exact ((homContraction C U A B).proj_dM_apply x).symm
  simp only [projectionBinaryDefect, LinearMap.sub_apply, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, map_sub, hp, Cp.differential_comp,
    C.differential_comp, map_add]
  simp only [hd]
  abel

include hbinary in
private theorem projectionBinaryDefect_retract_zero (X Y Z : O)
    (a : (quiver C).hom X Y) (b : (quiver C).hom Y Z) :
    projectionBinaryDefect C U Cp X Y Z
      ((homContraction C U X Y).incl ((homContraction C U X Y).proj a))
      ((homContraction C U Y Z).incl ((homContraction C U Y Z).proj b)) = 0 := by
  change projectHom C U X Z
      (Cp.m.comp X Y Z (includeHom C X Y (projectHom C U X Y a))
        (includeHom C Y Z (projectHom C U Y Z b))) -
    C.m.comp X Y Z (projectHom C U X Y (includeHom C X Y (projectHom C U X Y a)))
      (projectHom C U Y Z (includeHom C Y Z (projectHom C U Y Z b))) = 0
  rw [← hbinary]
  change (homContraction C U X Z).proj
      ((homContraction C U X Z).incl (C.m.comp X Y Z _ _)) -
    C.m.comp X Y Z ((homContraction C U X Y).proj
      ((homContraction C U X Y).incl _))
      ((homContraction C U Y Z).proj ((homContraction C U Y Z).incl _)) = 0
  rw [(homContraction C U X Z).proj_incl_apply,
    (homContraction C U X Y).proj_incl_apply,
    (homContraction C U Y Z).proj_incl_apply, sub_self]

/-- The explicit binary component of the reverse unit-pair comparison. -/
def reverseSecond (X Y Z : O) :
    (quiver C).hom X Y →ₗ[K] (quiver C).hom Y Z →ₗ[K] Q.hom X Z :=
  BinaryContraction.homotopy (homContraction C U X Y) (homContraction C U Y Z)
    (projectionBinaryDefect C U Cp X Y Z)

include hd hbinary in
/-- The raw projection and the binary tensor homotopy satisfy the binary A∞ functor equation. -/
theorem reverseSecond_equation (X Y Z : O)
    (a : (quiver C).hom X Y) (b : (quiver C).hom Y Z) :
    projectHom C U X Z (Cp.m.comp X Y Z a b) +
      reverseSecond C U Cp X Y Z (Cp.m.differential X Y a) b +
      reverseSecond C U Cp X Y Z a (Cp.m.differential Y Z b) =
        C.m.differential X Z (reverseSecond C U Cp X Y Z a b) +
          C.m.comp X Y Z (projectHom C U X Y a) (projectHom C U Y Z b) := by
  have h := BinaryContraction.homotopy_equation (homContraction C U X Y)
    (homContraction C U Y Z) (projectionBinaryDefect C U Cp X Y Z)
    (C.m.differential X Z) (projectionBinaryDefect_chain C U Cp hd X Y Z)
    (projectionBinaryDefect_retract_zero C U Cp hbinary X Y Z) a b
  change C.m.differential X Z (reverseSecond C U Cp X Y Z a b) +
      reverseSecond C U Cp X Y Z (unary C U X Y a) b +
      reverseSecond C U Cp X Y Z a (unary C U Y Z b) =
    projectHom C U X Z (Cp.m.comp X Y Z a b) -
      C.m.comp X Y Z (projectHom C U X Y a) (projectHom C U Y Z b) at h
  have he := (eq_sub_iff_add_eq).mp h
  rw [hd, hd, ← he]
  calc
    _ = C.m.differential X Z (reverseSecond C U Cp X Y Z a b) +
        C.m.comp X Y Z (projectHom C U X Y a) (projectHom C U Y Z b) +
        (reverseSecond C U Cp X Y Z (unary C U X Y a) b +
          reverseSecond C U Cp X Y Z (unary C U X Y a) b) +
        (reverseSecond C U Cp X Y Z a (unary C U Y Z b) +
          reverseSecond C U Cp X Y Z a (unary C U Y Z b)) := by abel
    _ = _ := by
      have hz (x : Q.hom X Z) : x + x = 0 := by
        rw [← two_smul K x, CharTwo.two_eq_zero (R := K), zero_smul]
      rw [hz, hz, add_zero, add_zero]

private theorem projectionBinaryDefect_mem_grade (X Y Z : O) {p q : ZMod 2}
    {a : (quiver C).hom X Y} {b : (quiver C).hom Y Z}
    (ha : a ∈ ((quiver C).grading X Y).piece p)
    (hb : b ∈ ((quiver C).grading Y Z).piece q) :
    projectionBinaryDefect C U Cp X Y Z a b ∈ (Q.grading X Z).piece (p + q) := by
  change projectHom C U X Z (Cp.m.comp X Y Z a b) -
    C.m.comp X Y Z (projectHom C U X Y a) (projectHom C U Y Z b) ∈ _
  exact Submodule.sub_mem _
    (projectHom_mem_grade C U X Z (Cp.comp_mem_grade X Y Z ha hb))
    (C.comp_mem_grade X Y Z (projectHom_mem_grade C U X Y ha)
      (projectHom_mem_grade C U Y Z hb))

/-- The reverse binary comparison has the required odd degree. -/
theorem reverseSecond_mem_grade (X Y Z : O) {p q : ZMod 2}
    {a : (quiver C).hom X Y} {b : (quiver C).hom Y Z}
    (ha : a ∈ ((quiver C).grading X Y).piece p)
    (hb : b ∈ ((quiver C).grading Y Z).piece q) :
    reverseSecond C U Cp X Y Z a b ∈ (Q.grading X Z).piece (p + q + 1) := by
  have hha : (homContraction C U X Y).homotopy a ∈
      ((quiver C).grading X Y).piece (p + 1) :=
    HomotopyUnitPair.homotopy_mem_grade (Q.grading X Y) ha
  have hhb : (homContraction C U Y Z).homotopy b ∈
      ((quiver C).grading Y Z).piece (q + 1) :=
    HomotopyUnitPair.homotopy_mem_grade (Q.grading Y Z) hb
  have hpa : (homContraction C U X Y).incl ((homContraction C U X Y).proj a) ∈
      ((quiver C).grading X Y).piece p :=
    HomotopyUnitPair.inclusion_mem_grade (Q.grading X Y) (projectHom_mem_grade C U X Y ha)
  change projectionBinaryDefect C U Cp X Y Z ((homContraction C U X Y).homotopy a) b +
    projectionBinaryDefect C U Cp X Y Z
      ((homContraction C U X Y).incl ((homContraction C U X Y).proj a))
      ((homContraction C U Y Z).homotopy b) ∈ _
  exact Submodule.add_mem _
    (by simpa only [add_assoc, add_left_comm, add_comm] using
      projectionBinaryDefect_mem_grade C U Cp X Y Z hha hb)
    (by simpa only [add_assoc] using
      projectionBinaryDefect_mem_grade C U Cp X Y Z hpa hhb)

/-- The reverse binary comparison vanishes when both inputs are old cochains. -/
theorem reverseSecond_includeHom (X Y Z : O) (a : Q.hom X Y) (b : Q.hom Y Z) :
    reverseSecond C U Cp X Y Z (includeHom C X Y a) (includeHom C Y Z b) = 0 := by
  change projectionBinaryDefect C U Cp X Y Z
      ((homContraction C U X Y).homotopy ((homContraction C U X Y).incl a))
      ((homContraction C U Y Z).incl b) +
    projectionBinaryDefect C U Cp X Y Z
      ((homContraction C U X Y).incl
        ((homContraction C U X Y).proj ((homContraction C U X Y).incl a)))
      ((homContraction C U Y Z).homotopy ((homContraction C U Y Z).incl b)) = 0
  simp

end JainFirst.AInfinityCategory.HomotopyUnitExtension
