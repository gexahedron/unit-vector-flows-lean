module

public import JainFirst.TwistedComplexComparison
public import JainFirst.TwistedComplexCones
import all JainFirst.TwistedComplexComparison
import all JainFirst.TwistedComplexShifts
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexPathSums
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.ParityAInfinityFunctor

/-!
# Shift compatibility of the unary twisted comparison

The comparison commutes with reindexing both parities under shifts. On one-summand
complexes it is identified with the original unary comparison on cohomology.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe u v u' v' w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'} (F : C.ParityFunctor D)

private theorem mapShift_eq_type (T S : C.OneSidedTwistedComplex) (s t p : ZMod 2) :
    ((homCohomologyGrading (map F (T.shiftBy s)) (map F (S.shiftBy t))).piece p : Type v') =
      ((homCohomologyGrading ((map F T).shiftBy s) ((map F S).shiftBy t)).piece p : Type v') :=
  rfl

/-- The cohomology equivalence given by shifting the two images and reindexing parity. -/
def mappedShiftHomEquiv (T S : C.OneSidedTwistedComplex) (s t p : ZMod 2) :
    (homCohomologyGrading (map F (T.shiftBy s)) (map F (S.shiftBy t))).piece p ≃
      (homCohomologyGrading (map F T) (map F S)).piece (p + t - s) :=
  (Equiv.cast (mapShift_eq_type F T S s t p)).trans
    (homCohomologyShiftEquiv (map F T) (map F S) s t p).toEquiv

/-- The parity reindexing equivalences at the two endpoints commute with the twisted
unary comparison. -/
theorem mapHomCohomologyAt_shiftBy (T S : C.OneSidedTwistedComplex) (s t p : ZMod 2)
    (x : (homCohomologyGrading (T.shiftBy s) (S.shiftBy t)).piece p) :
    mappedShiftHomEquiv F T S s t p
        (mapHomCohomologyAt F (T.shiftBy s) (S.shiftBy t) p x) =
      mapHomCohomologyAt F T S (p + t - s) (homCohomologyShiftEquiv T S s t p x) := by
  apply Subtype.ext
  unfold mappedShiftHomEquiv homCohomologyShiftEquiv mapHomCohomologyAt mapHomCohomology
  rfl

private theorem mappedSingleCochainEquiv_chain (X Y : O) (s t : ZMod 2) :
    (mappedSingleCochainEquiv F X Y s t).toLinearMap ∘ₗ
        homDifferential (map F (single C X s)) (map F (single C Y t)) =
      D.m.differential (F.obj X) (F.obj Y) ∘ₗ (mappedSingleCochainEquiv F X Y s t).toLinearMap := by
  apply LinearMap.ext
  intro f
  change homDifferential (map F (single C X s)) (map F (single C Y t)) f
      (0 : Fin 1) (0 : Fin 1) =
    D.m.differential (F.obj X) (F.obj Y) (f (0 : Fin 1) (0 : Fin 1))
  rw [homDifferential_eq_matrix]
  refine mixedOperation_diagonal (φ := id) D.m
    (map F (single C X s)) (map F (single C Y t)) f (0 : Fin 1) (0 : Fin 1) ?_
  intro i j hij
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  exact (lt_irrefl _ hij).elim

/-- Cohomology of a Hom between mapped singleton complexes is computed in the original
target category by evaluation at the sole matrix entry. -/
def mappedSingleHomCohomologyEquiv (X Y : O) (s t : ZMod 2) :
    TwistedHomCohomology (map F (single C X s)) (map F (single C Y t)) ≃ₗ[K]
      D.HomCohomology (F.obj X) (F.obj Y) :=
  (mappedSingleCochainEquiv F X Y s t).homologyEquiv
    (homDifferential_sq _ _) (D.differential_sq _ _) (mappedSingleCochainEquiv_chain F X Y s t)

/-- In the one-summand identifications the twisted unary comparison is the original
cohomology map, for any two summand shifts. -/
theorem mappedSingleHomCohomologyEquiv_natural (X Y : O) (s t : ZMod 2)
    (x : TwistedHomCohomology (single C X s) (single C Y t)) :
    mappedSingleHomCohomologyEquiv F X Y s t
        (mapHomCohomology F (single C X s) (single C Y t) x) =
      F.cohomologyMap X Y (singleHomCohomologyEquiv X Y s t x) := by
  let U := single C X s
  let V := single C Y t
  obtain ⟨z, rfl⟩ := (homDifferential U V).homologyπ_surjective (homDifferential_sq U V) x
  simp only [LinearMap.homologyπ_apply, mappedSingleHomCohomologyEquiv, mapHomCohomology,
    singleHomCohomologyEquiv, ParityFunctor.cohomologyMap, LinearEquiv.homologyEquiv_mk,
    LinearMap.homologyMap_mk]
  congr 1
  apply Subtype.ext
  exact mapHomLinear_single_entry F X Y s t z.val

private theorem mappedSingleCochainEquiv_mem (X Y : O) (s t p : ZMod 2)
    (f : HomCochains (map F (single C X s)) (map F (single C Y t))) :
    mappedSingleCochainEquiv F X Y s t f ∈
      (Q'.grading (F.obj X) (F.obj Y)).piece (p + t - s) ↔
    f ∈ homPiece (map F (single C X s)) (map F (single C Y t)) p := by
  rw [mem_homPiece_iff]
  constructor
  · intro h i j
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    exact h
  · intro h
    exact h (0 : Fin 1) (0 : Fin 1)

private theorem mappedSingleHomCohomologyEquiv_mem (X Y : O) (s t p : ZMod 2)
    (x : TwistedHomCohomology (map F (single C X s)) (map F (single C Y t))) :
    mappedSingleHomCohomologyEquiv F X Y s t x ∈
      (D.cohomologyGrading (F.obj X) (F.obj Y)).piece (p + t - s) ↔
    x ∈ (homCohomologyGrading (map F (single C X s)) (map F (single C Y t))).piece p := by
  let U := map F (single C X s)
  let V := map F (single C Y t)
  let d := homDifferential U V
  let d' := D.m.differential (F.obj X) (F.obj Y)
  let e := mappedSingleCochainEquiv F X Y s t
  let E := mappedSingleHomCohomologyEquiv F X Y s t
  have h (f : HomCochains U V) : e (d f) = d' (e f) :=
    LinearMap.congr_fun (mappedSingleCochainEquiv_chain F X Y s t) f
  let up (z : LinearMap.ker d) : D.Cycles (F.obj X) (F.obj Y) :=
    ⟨e z.val, LinearMap.mem_ker.mpr (by rw [← h, LinearMap.mem_ker.mp z.prop, map_zero])⟩
  let down (z : D.Cycles (F.obj X) (F.obj Y)) : LinearMap.ker d :=
    ⟨e.symm z.val, LinearMap.mem_ker.mpr (by
      apply e.injective
      rw [h, e.apply_symm_apply, LinearMap.mem_ker.mp z.prop, map_zero])⟩
  have hc (z : LinearMap.ker d) :
      E (d.homologyπ (homDifferential_sq U V) z) =
        D.cohomologyClass (F.obj X) (F.obj Y) (up z) := by
    simp only [LinearMap.homologyπ_apply]
    exact LinearEquiv.homologyEquiv_mk e (homDifferential_sq U V) (D.differential_sq _ _)
      (mappedSingleCochainEquiv_chain F X Y s t) z
  change E x ∈ _ ↔ _
  rw [D.mem_cohomologyGrading_iff, mem_homCohomologyGrading_iff]
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨down z, (mappedSingleCochainEquiv_mem F X Y s t p _).mp ?_, E.injective ?_⟩
    · change e (e.symm z.val) ∈ _
      rwa [e.apply_symm_apply]
    · rw [hc, show up (down z) = z from Subtype.ext (e.apply_symm_apply z.val)]
      exact he
  · rintro ⟨z, hz, rfl⟩
    exact ⟨up z, (mappedSingleCochainEquiv_mem F X Y s t p _).mpr hz, (hc z).symm⟩

/-- Original target cohomology in parity `n` identifies with even Hom cohomology
between the two mapped singletons whose target is shifted by `n`. -/
def mappedSingleShiftedHomEquiv (X Y : O) (n : ℤ) :
    (D.cohomologyGrading (F.obj X) (F.obj Y)).piece (n : ZMod 2) ≃ₗ[K]
      (homCohomologyGrading (map F (single C X 0)) (map F (single C Y (n : ZMod 2)))).piece 0 where
  toFun x :=
    let E := mappedSingleHomCohomologyEquiv F X Y 0 (n : ZMod 2)
    ⟨E.symm x.val, (mappedSingleHomCohomologyEquiv_mem F X Y 0 (n : ZMod 2) 0 _).mp (by
      rw [E.apply_symm_apply, zero_add, sub_zero]
      exact x.prop)⟩
  invFun z :=
    ⟨mappedSingleHomCohomologyEquiv F X Y 0 (n : ZMod 2) z.val, by
      simpa only [zero_add, sub_zero] using
        (mappedSingleHomCohomologyEquiv_mem F X Y 0 (n : ZMod 2) 0 _).mpr z.prop⟩
  left_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- The shifted singleton square commutes for the actual unary comparisons on both
the original and the twisted Hom cohomology. -/
theorem mapHomCohomologyAt_singleShifted (X Y : O) (n : ℤ)
    (x : (C.cohomologyGrading X Y).piece (n : ZMod 2)) :
    mapHomCohomologyAt F (single C X 0) (single C Y (n : ZMod 2)) 0
        (singleShiftedHomEquiv X Y n x) =
      mappedSingleShiftedHomEquiv F X Y n (F.cohomologyMapAt X Y (n : ZMod 2) x) := by
  apply Subtype.ext
  let E := mappedSingleHomCohomologyEquiv F X Y 0 (n : ZMod 2)
  let e := singleHomCohomologyEquiv (C := C) X Y 0 (n : ZMod 2)
  change mapHomCohomology F (single C X 0) (single C Y (n : ZMod 2)) (e.symm x.val) =
    E.symm (F.cohomologyMap X Y x.val)
  apply E.injective
  rw [E.apply_symm_apply]
  rw [show E (mapHomCohomology F (single C X 0) (single C Y (n : ZMod 2)) (e.symm x.val)) =
      F.cohomologyMap X Y (e (e.symm x.val)) from
    mappedSingleHomCohomologyEquiv_natural F X Y 0 (n : ZMod 2) (e.symm x.val)]
  rw [e.apply_symm_apply]

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
