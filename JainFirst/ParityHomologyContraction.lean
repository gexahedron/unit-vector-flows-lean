/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.AInfinityCohomology
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
import all JainFirst.AInfinityCohomology

/-!
# Parity contractions onto cohomology

A square-zero odd differential on a parity-graded vector space contracts onto its
cohomology, with even inclusion and parityProjection and odd parityHomotopy. The proof adapts
Tau Ceti's integer-graded `Contraction.Linear.Homology` to `ZMod 2`. Homogeneous
splittings are constructed by taking the appropriate parity part of a linear
section, so no integer lift of the grading is assumed.

This supplies the linear input for homological transfer. Higher A∞ operations
are not part of this construction.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open DirectSum LinearMap TauCeti

namespace TauCeti.InternalGrading

universe uK uM uN

section Splitting

variable {K : Type uK} [Semiring K]
  {M : Type uM} [AddCommMonoid M] [Module K M]
  {N : Type uN} [AddCommMonoid N] [Module K N]
  (G : InternalGrading K M (ZMod 2)) (H : InternalGrading K N (ZMod 2))

/-- Projection onto a single homogeneous parity piece, regarded in the total module. -/
@[expose]
def parityProjection (p : ZMod 2) : M →ₗ[K] M :=
  (G.piece p).subtype ∘ₗ DirectSum.component K _ (fun q ↦ G.piece q) p ∘ₗ
    (DirectSum.decomposeLinearEquiv G.piece).toLinearMap

/-- Homogeneous projection is the corresponding component of the decomposition. -/
theorem parityProjection_apply (p : ZMod 2) (x : M) :
    parityProjection G p x = (DirectSum.decompose G.piece x p : M) := rfl

/-- Retain the degree-`r` component of a linear map between parity-graded modules. -/
def parityHomogeneousPart (f : M →ₗ[K] N) (r : ZMod 2) : M →ₗ[K] N :=
  ∑ p : ZMod 2, parityProjection H (p + r) ∘ₗ f ∘ₗ parityProjection G p

/-- On homogeneous inputs, the homogeneous part selects one output component. -/
theorem parityHomogeneousPart_apply_of_mem (f : M →ₗ[K] N) (r : ZMod 2)
    {p : ZMod 2} {x : M} (hx : x ∈ G.piece p) :
    parityHomogeneousPart G H f r x = (DirectSum.decompose H.piece (f x) (p + r) : N) := by
  classical
  rw [parityHomogeneousPart, LinearMap.sum_apply]
  rw [Finset.sum_eq_single p]
  · simp only [LinearMap.comp_apply, parityProjection_apply,
      DirectSum.decompose_of_mem_same G.piece hx]
  · intro q hq hqp
    simp only [LinearMap.comp_apply, parityProjection_apply,
      DirectSum.decompose_of_mem_ne G.piece hx (Ne.symm hqp), map_zero]
  · simp

/-- Taking the parity part produces a homogeneous map of the indicated degree. -/
theorem parityHomogeneousPart_isHomogeneous (f : M →ₗ[K] N) (r : ZMod 2) :
    TauCeti.LinearMap.IsHomogeneous (parityHomogeneousPart G H f r) G.piece H.piece r := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p x hx
  rw [parityHomogeneousPart_apply_of_mem G H f r hx]
  exact (DirectSum.decompose H.piece (f x) (p + r)).property

/-- A surjective homogeneous map of parity-graded modules has a homogeneous section
when its target is projective. -/
theorem parityExists_homogeneous_rightInverse [Module.Projective K N] {f : M →ₗ[K] N}
    {r : ZMod 2} (hf : TauCeti.LinearMap.IsHomogeneous f G.piece H.piece r)
    (hsurj : Function.Surjective f) :
    ∃ g : N →ₗ[K] M, f ∘ₗ g = LinearMap.id ∧
      TauCeti.LinearMap.IsHomogeneous g H.piece G.piece (-r) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨parityHomogeneousPart H G s (-r), H.linearMap_ext (fun p x hx ↦ ?_),
    parityHomogeneousPart_isHomogeneous H G s (-r)⟩
  change f (parityHomogeneousPart H G s (-r) x) = x
  rw [parityHomogeneousPart_apply_of_mem H G s (-r) hx, hf.map_decompose]
  have hsx : f (s x) = x := LinearMap.congr_fun hs x
  rw [hsx, neg_add_cancel_right]
  exact DirectSum.decompose_of_mem_same H.piece hx

end Splitting

variable {K : Type uK} {M : Type uM} [DivisionRing K] [AddCommGroup M] [Module K M]
  (G : InternalGrading K M (ZMod 2)) {d : Module.End K M}
  (hhom : TauCeti.LinearMap.IsHomogeneous d G.piece G.piece 1) (hd : d ∘ₗ d = 0)

/-! ### A homogeneous section of the differential onto its image -/

/-- The grading of the image of `d` by its homogeneous elements. -/
private def parityRangeGrading : InternalGrading K (range d) (ZMod 2) :=
  G.submodule (range d) hhom.isHomogeneous_range

/-- A homogeneous section of degree `-1` of the corestriction of `d` to its image. -/
private def parityRangeSection : range d →ₗ[K] M :=
  Classical.choose (parityExists_homogeneous_rightInverse G (G.parityRangeGrading hhom)
    (G.isHomogeneous_rangeRestrict hhom) d.surjective_rangeRestrict)

private theorem parityRangeRestrict_comp_rangeSection :
    d.rangeRestrict ∘ₗ G.parityRangeSection hhom = LinearMap.id :=
  (Classical.choose_spec (parityExists_homogeneous_rightInverse G (G.parityRangeGrading hhom)
    (G.isHomogeneous_rangeRestrict hhom) d.surjective_rangeRestrict)).1

private theorem parityIsHomogeneous_rangeSection :
    TauCeti.LinearMap.IsHomogeneous (G.parityRangeSection hhom)
      (G.parityRangeGrading hhom).piece G.piece
      (-1) :=
  (Classical.choose_spec (parityExists_homogeneous_rightInverse G (G.parityRangeGrading hhom)
    (G.isHomogeneous_rangeRestrict hhom) d.surjective_rangeRestrict)).2

private theorem parityRangeRestrict_rangeSection (b : range d) :
    d.rangeRestrict (G.parityRangeSection hhom b) = b :=
  LinearMap.congr_fun (G.parityRangeRestrict_comp_rangeSection hhom) b

/-- The section is a preimage under `d`. -/
private theorem parityApply_rangeSection (b : range d) : d (G.parityRangeSection hhom b) = b :=
  congrArg Subtype.val (G.parityRangeRestrict_rangeSection hhom b)

private theorem parityCoe_rangeRestrict (x : M) : (d.rangeRestrict x : M) = d x :=
  rfl

/-- A cycle has zero image in the image of `d`. -/
private theorem parityRangeRestrict_eq_zero_of_mem_ker {x : M} (hx : x ∈ LinearMap.ker d) :
    d.rangeRestrict x = 0 :=
  Subtype.ext hx

/-! ### Homogeneous cycle representatives -/

/-- A homogeneous choice of cycle representatives of homology classes. -/
private def parityRepresentative : d.homology hd →ₗ[K] LinearMap.ker d :=
  Classical.choose (parityExists_homogeneous_rightInverse (G.ker hhom) (G.homology hhom hd)
    (G.isHomogeneous_homologyπ hhom hd) (d.homologyπ_surjective hd))

private theorem parityHomologyπ_representative (y : d.homology hd) :
    d.homologyπ hd (G.parityRepresentative hhom hd y) = y :=
  LinearMap.congr_fun (Classical.choose_spec
    (parityExists_homogeneous_rightInverse (G.ker hhom) (G.homology hhom hd)
      (G.isHomogeneous_homologyπ hhom hd) (d.homologyπ_surjective hd))).1 y

private theorem parityIsHomogeneous_representative :
    TauCeti.LinearMap.IsHomogeneous (G.parityRepresentative hhom hd) (G.homology hhom hd).piece
      (G.ker hhom).piece 0 :=
  (Classical.choose_spec (parityExists_homogeneous_rightInverse (G.ker hhom) (G.homology hhom hd)
    (G.isHomogeneous_homologyπ hhom hd) (d.homologyπ_surjective hd))).2

/-! ### The parityContraction data -/

/-- The inclusion: a homology class goes to its chosen parityRepresentative. -/
private def parityIncl : d.homology hd →ₗ[K] M :=
  (LinearMap.ker d).subtype ∘ₗ G.parityRepresentative hhom hd

private theorem parityIncl_apply (y : d.homology hd) :
    G.parityIncl hhom hd y = G.parityRepresentative hhom hd y :=
  rfl

private theorem parityCycleProjection_mem_ker (x : M) :
    x - G.parityRangeSection hhom (d.rangeRestrict x) ∈ LinearMap.ker d := by
  rw [LinearMap.mem_ker, map_sub, parityApply_rangeSection, parityCoe_rangeRestrict, sub_self]

/-- The projection `q = 1 - s d` onto the cycles. -/
private def parityCycleProjection : M →ₗ[K] LinearMap.ker d :=
  (LinearMap.id - G.parityRangeSection hhom ∘ₗ d.rangeRestrict).codRestrict (LinearMap.ker d)
    (G.parityCycleProjection_mem_ker hhom)

private theorem parityCoe_cycleProjection (x : M) :
    (G.parityCycleProjection hhom x : M) = x - G.parityRangeSection hhom (d.rangeRestrict x) :=
  rfl

private theorem parityCycleProjection_of_mem_ker {x : M} (hx : x ∈ LinearMap.ker d) :
    G.parityCycleProjection hhom x = ⟨x, hx⟩ := by
  apply Subtype.ext
  rw [parityCoe_cycleProjection, parityRangeRestrict_eq_zero_of_mem_ker hx, map_zero, sub_zero]

private theorem parityCycleProjection_rangeSection (b : range d) :
    G.parityCycleProjection hhom (G.parityRangeSection hhom b) = 0 := by
  apply Subtype.ext
  rw [parityCoe_cycleProjection, parityRangeRestrict_rangeSection, sub_self, ZeroMemClass.coe_zero]

private theorem parityIsHomogeneous_cycleProjection :
    TauCeti.LinearMap.IsHomogeneous (G.parityCycleProjection hhom) G.piece (G.ker hhom).piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    rw [add_zero, mem_ker_piece, parityCoe_cycleProjection]
    exact Submodule.sub_mem _ hx <| by
      simpa only [add_neg_cancel_right] using (G.parityIsHomogeneous_rangeSection hhom).map_mem
        ((G.isHomogeneous_rangeRestrict hhom).map_mem hx)

/-- The projection: the class of the cycle `q x`. -/
private def parityProj : M →ₗ[K] d.homology hd :=
  d.homologyπ hd ∘ₗ G.parityCycleProjection hhom

private theorem parityProj_apply (x : M) :
    G.parityProj hhom hd x = d.homologyπ hd (G.parityCycleProjection hhom x) :=
  rfl

private theorem parityCycleProjection_incl (y : d.homology hd) :
    G.parityCycleProjection hhom (G.parityIncl hhom hd y) = G.parityRepresentative hhom hd y :=
  G.parityCycleProjection_of_mem_ker hhom (G.parityRepresentative hhom hd y).2

private theorem parityProj_incl (y : d.homology hd) :
    G.parityProj hhom hd (G.parityIncl hhom hd y) = y := by
  rw [parityProj_apply, parityCycleProjection_incl, parityHomologyπ_representative]

include hd in
private theorem parityApply_mem_ker (x : M) : d x ∈ LinearMap.ker d := by
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hd, LinearMap.zero_apply]

private theorem parityProj_apply_apply (x : M) : G.parityProj hhom hd (d x) = 0 := by
  rw [parityProj_apply, G.parityCycleProjection_of_mem_ker hhom (parityApply_mem_ker hd x),
    homologyπ_eq_zero_iff]
  exact mem_range_self d x

private theorem parityProj_rangeSection (b : range d) :
    G.parityProj hhom hd (G.parityRangeSection hhom b) = 0 := by
  rw [parityProj_apply, parityCycleProjection_rangeSection, map_zero]

/-- The cycle `q x - i (p x)` is a boundary, since its class vanishes. -/
private theorem parityCycleProjection_sub_incl_proj_mem_range (x : M) :
    (G.parityCycleProjection hhom x : M) -
      G.parityIncl hhom hd (G.parityProj hhom hd x) ∈ range d := by
  have h := (d.homologyπ_eq_zero_iff hd
    (G.parityCycleProjection hhom x -
      G.parityRepresentative hhom hd (G.parityProj hhom hd x))).1 (by
      rw [map_sub, parityHomologyπ_representative, parityProj_apply, sub_self])
  rw [parityIncl_apply]
  simpa only [Submodule.coe_sub] using h

/-- The boundary `q x - i (p x)`. -/
private def parityResidual : M →ₗ[K] range d :=
  ((LinearMap.ker d).subtype ∘ₗ G.parityCycleProjection hhom -
      G.parityIncl hhom hd ∘ₗ G.parityProj hhom hd).codRestrict (range d)
    (G.parityCycleProjection_sub_incl_proj_mem_range hhom hd)

private theorem parityCoe_residual (x : M) :
    (G.parityResidual hhom hd x : M) =
      G.parityCycleProjection hhom x - G.parityIncl hhom hd (G.parityProj hhom hd x) :=
  rfl

private theorem parityResidual_apply (x : M) :
    G.parityResidual hhom hd (d x) = d.rangeRestrict x := by
  apply Subtype.ext
  rw [parityCoe_residual, parityProj_apply_apply, map_zero, sub_zero,
    G.parityCycleProjection_of_mem_ker hhom (parityApply_mem_ker hd x), parityCoe_rangeRestrict]

private theorem parityResidual_incl (y : d.homology hd) :
    G.parityResidual hhom hd (G.parityIncl hhom hd y) = 0 := by
  apply Subtype.ext
  rw [parityCoe_residual, parityProj_incl, parityCycleProjection_incl, parityIncl_apply, sub_self,
    ZeroMemClass.coe_zero]

private theorem parityResidual_rangeSection (b : range d) :
    G.parityResidual hhom hd (G.parityRangeSection hhom b) = 0 := by
  apply Subtype.ext
  rw [parityCoe_residual, parityCycleProjection_rangeSection, parityProj_rangeSection,
    map_zero, sub_zero,
    ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

/-- The homotopy `h x = s (q x - i (p x))`. -/
private def parityHomotopy : Module.End K M :=
  G.parityRangeSection hhom ∘ₗ G.parityResidual hhom hd

private theorem parityHomotopy_apply (x : M) :
    G.parityHomotopy hhom hd x = G.parityRangeSection hhom (G.parityResidual hhom hd x) :=
  rfl

private theorem parityHomotopy_rangeSection (b : range d) :
    G.parityHomotopy hhom hd (G.parityRangeSection hhom b) = 0 := by
  rw [parityHomotopy_apply, parityResidual_rangeSection, map_zero]

/-! ### The parityContraction -/

/-- Over a division ring, a graded vector space with a square-zero differential `d` of degree one
**contracts onto its homology** `ker d ⧸ im d` with zero differential.  The inclusion chooses
homogeneous cycle representatives, the projection takes the class of the cycle `x - s (d x)` for
a homogeneous section `s` of `d` onto its image, and the homotopy is `s` applied to the boundary
`x - s (d x) - i (p x)`.  The inclusion and projection have degree zero and the homotopy has
degree `-1` (`parityIsHomogeneous_contraction_incl`, `parityIsHomogeneous_contraction_proj`,
`parityIsHomogeneous_contraction_homotopy`). -/
def parityContraction :
    LinearSpecialContraction d (0 : Module.End K (d.homology hd)) where
  incl := G.parityIncl hhom hd
  proj := G.parityProj hhom hd
  homotopy := G.parityHomotopy hhom hd
  dM_comp_incl := LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
      parityIncl_apply]
    exact (G.parityRepresentative hhom hd y).2
  proj_comp_dM := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, parityProj_apply_apply, LinearMap.zero_comp, LinearMap.zero_apply]
  proj_comp_incl := LinearMap.ext (G.parityProj_incl hhom hd)
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun x ↦ by
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, parityHomotopy_apply,
      parityApply_rangeSection, parityCoe_residual, parityHomotopy_apply, parityResidual_apply,
      LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, parityCoe_cycleProjection]
    abel
  homotopy_comp_incl := LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, parityHomotopy_apply, parityResidual_incl, map_zero,
      LinearMap.zero_apply]
  proj_comp_homotopy := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, parityHomotopy_apply, parityProj_rangeSection, LinearMap.zero_apply]
  homotopy_comp_homotopy := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, G.parityHomotopy_apply hhom hd x, parityHomotopy_rangeSection,
      LinearMap.zero_apply]

private theorem parityContraction_incl :
    (G.parityContraction hhom hd).incl = G.parityIncl hhom hd :=
  rfl

private theorem parityContraction_proj :
    (G.parityContraction hhom hd).proj = G.parityProj hhom hd :=
  rfl

private theorem parityContraction_homotopy :
    (G.parityContraction hhom hd).homotopy = G.parityHomotopy hhom hd :=
  rfl

private theorem parityIsHomogeneous_incl :
    TauCeti.LinearMap.IsHomogeneous (G.parityIncl hhom hd) (G.homology hhom hd).piece G.piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.2 fun _ y hy ↦ by
    rw [parityIncl_apply]
    exact (G.mem_ker_piece hhom).1 ((G.parityIsHomogeneous_representative hhom hd).map_mem hy)

private theorem parityIsHomogeneous_proj :
    TauCeti.LinearMap.IsHomogeneous (G.parityProj hhom hd) G.piece (G.homology hhom hd).piece 0 :=
  TauCeti.LinearMap.isHomogeneous_def.2 fun _ x hx ↦ by
    rw [parityProj_apply]
    simpa only [add_zero] using (G.isHomogeneous_homologyπ hhom hd).map_mem
      ((G.parityIsHomogeneous_cycleProjection hhom).map_mem hx)

/-- The inclusion of the homology contraction takes values in the cycles. -/
theorem parityContraction_incl_mem_ker (y : d.homology hd) :
    (G.parityContraction hhom hd).incl y ∈ LinearMap.ker d := by
  rw [parityContraction_incl, parityIncl_apply]
  exact (G.parityRepresentative hhom hd y).2

/-- The inclusion of the homology contraction chooses a cycle representing the given class. -/
theorem parityHomologyπ_contraction_incl (y : d.homology hd) :
    d.homologyπ hd ⟨_, G.parityContraction_incl_mem_ker hhom hd y⟩ = y := by
  simp only [parityContraction_incl, parityIncl_apply, Subtype.coe_eta]
  exact G.parityHomologyπ_representative hhom hd y

/-- The projection of the homology contraction sends a cycle to its homology class. -/
@[simp]
theorem parityContraction_proj_of_mem_ker {x : M} (hx : x ∈ LinearMap.ker d) :
    (G.parityContraction hhom hd).proj x = d.homologyπ hd ⟨x, hx⟩ := by
  rw [parityContraction_proj, parityProj_apply, G.parityCycleProjection_of_mem_ker hhom hx]

/-- The inclusion of the homology contraction has degree zero. -/
theorem parityIsHomogeneous_contraction_incl :
    TauCeti.LinearMap.IsHomogeneous (G.parityContraction hhom hd).incl
      (G.homology hhom hd).piece G.piece 0 := by
  rw [parityContraction_incl]
  exact G.parityIsHomogeneous_incl hhom hd

/-- The projection of the homology contraction has degree zero. -/
theorem parityIsHomogeneous_contraction_proj :
    TauCeti.LinearMap.IsHomogeneous (G.parityContraction hhom hd).proj G.piece
      (G.homology hhom hd).piece 0 := by
  rw [parityContraction_proj]
  exact G.parityIsHomogeneous_proj hhom hd

/-- The homotopy of the homology contraction has degree `-1`. -/
theorem parityIsHomogeneous_contraction_homotopy :
    TauCeti.LinearMap.IsHomogeneous (G.parityContraction hhom hd).homotopy G.piece G.piece
      (-1) :=
  TauCeti.LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    rw [parityContraction_homotopy, parityHomotopy_apply]
    refine (G.parityIsHomogeneous_rangeSection hhom).map_mem ?_
    rw [parityRangeGrading, mem_submodule_piece, parityCoe_residual]
    refine Submodule.sub_mem _ ?_ ?_
    · simpa only [add_zero, mem_ker_piece] using
        (G.parityIsHomogeneous_cycleProjection hhom).map_mem hx
    · simpa only [add_zero] using
        (G.parityIsHomogeneous_incl hhom hd).map_mem
          ((G.parityIsHomogeneous_proj hhom hd).map_mem hx)

end TauCeti.InternalGrading

namespace JainFirst.AInfinityCategory

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

/-- Every parity Hom complex contracts onto its cohomology with zero differential. -/
@[expose]
def homCohomologyContraction (X Y : O) :
    TauCeti.LinearSpecialContraction (C.m.differential X Y)
      (0 : Module.End K (C.HomCohomology X Y)) :=
  (Q.grading X Y).parityContraction (C.differential_isHomogeneous X Y)
    (C.differential_sq X Y)

/-- The Hom contraction chooses a cycle representative of each class. -/
theorem homCohomologyContraction_incl_class (X Y : O) (a : C.HomCohomology X Y) :
    C.cohomologyClass X Y
      ⟨(C.homCohomologyContraction X Y).incl a,
        (Q.grading X Y).parityContraction_incl_mem_ker
          (C.differential_isHomogeneous X Y) (C.differential_sq X Y) a⟩ = a :=
  (Q.grading X Y).parityHomologyπ_contraction_incl
    (C.differential_isHomogeneous X Y) (C.differential_sq X Y) a

/-- The Hom contraction projection is the usual quotient map on cycles. -/
theorem homCohomologyContraction_proj_cycle (X Y : O) (a : C.Cycles X Y) :
    (C.homCohomologyContraction X Y).proj a = C.cohomologyClass X Y a :=
  (Q.grading X Y).parityContraction_proj_of_mem_ker
    (C.differential_isHomogeneous X Y) (C.differential_sq X Y) a.property

/-- The cycle representatives chosen by the Hom contraction preserve parity. -/
theorem homCohomologyContraction_incl_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (C.homCohomologyContraction X Y).incl
      (C.cohomologyGrading X Y).piece (Q.grading X Y).piece (0 : ZMod 2) := by
  simpa only [homCohomologyContraction, cohomologyGrading] using
    (Q.grading X Y).parityIsHomogeneous_contraction_incl
      (C.differential_isHomogeneous X Y) (C.differential_sq X Y)

/-- The Hom contraction projection preserves parity. -/
theorem homCohomologyContraction_proj_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (C.homCohomologyContraction X Y).proj
      (Q.grading X Y).piece (C.cohomologyGrading X Y).piece (0 : ZMod 2) := by
  simpa only [homCohomologyContraction, cohomologyGrading] using
    (Q.grading X Y).parityIsHomogeneous_contraction_proj
      (C.differential_isHomogeneous X Y) (C.differential_sq X Y)

/-- The contracting homotopy of a Hom complex is odd. -/
theorem homCohomologyContraction_homotopy_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (C.homCohomologyContraction X Y).homotopy
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) := by
  simpa only [homCohomologyContraction, show (-1 : ZMod 2) = 1 by decide] using
    (Q.grading X Y).parityIsHomogeneous_contraction_homotopy
    (C.differential_isHomogeneous X Y) (C.differential_sq X Y)

end JainFirst.AInfinityCategory
