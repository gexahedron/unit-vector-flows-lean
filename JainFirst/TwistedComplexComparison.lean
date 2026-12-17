module

public import JainFirst.TwistedComplexHom
public import JainFirst.TwistedComplexShifts
public import JainFirst.FiniteFilteredHomology
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.AInfinityCohomology
import all JainFirst.FiniteFilteredHomology
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.TwistedComplexShifts

/-!
# Hom cohomology comparisons for one-sided twisted complexes

Each term in the twisted differential or unary functor map moves the source coordinate
backward and the target coordinate forward. The diagonal terms are the original unary
maps. A finite coordinate filtration therefore propagates Hom quasi-isomorphisms from the
summands to the twisted complexes.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open IncreasingPath

universe w u v u' v'

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

private def entryWeight {m n : ℕ} (i : Fin m) (j : Fin n) := m - i.val + j.val

private theorem twoVertex_path {m n : ℕ} (i : Fin m) (j : Fin n) :
    {leftBlock m n i, rightBlock m n j} ⊆ Icc (leftBlock m n i) (rightBlock m n j) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_Icc.mpr ⟨le_rfl, (leftBlock_lt i j).le⟩
  · obtain rfl := mem_singleton.mp hx
    exact mem_Icc.mpr ⟨(leftBlock_lt i j).le, le_rfl⟩

private def twoVertex {m n : ℕ} (i : Fin m) (j : Fin n) :
    IncreasingPath (leftBlock m n i) (rightBlock m n j) :=
  ⟨{leftBlock m n i, rightBlock m n j}, twoVertex_path i j, by simp, by simp, leftBlock_lt i j⟩

private theorem cross_eq_twoVertex {m n : ℕ} (i : Fin m) (j : Fin n)
    (P : IncreasingPath (leftBlock m n i) (rightBlock m n j)) (e : Fin P.arity)
    (hl : P.left e = leftBlock m n i) (hr : P.right e = rightBlock m n j) :
    P = twoVertex i j := by
  apply Subtype.ext
  ext x
  change x ∈ P.val ↔ x ∈ {leftBlock m n i, rightBlock m n j}
  constructor
  · intro h
    have hx := mem_Icc.mp (P.prop.1 h)
    by_cases ha : x = leftBlock m n i
    · exact mem_insert.mpr (Or.inl ha)
    by_cases hb : x = rightBlock m n j
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hb))
    exact (P.no_vertex_between e h
      (mem_Ioo.mpr ⟨hl.symm ▸ hx.1.lt_of_ne (Ne.symm ha), hr.symm ▸ hx.2.lt_of_ne hb⟩)).elim
  · intro h
    rcases mem_insert.mp h with rfl | hh
    · exact P.prop.2.1
    · obtain rfl := mem_singleton.mp hh
      exact P.prop.2.2.1

omit [CharP K 2] in
private theorem components_extend_one {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ) (X Y : O) (x : Q.hom X Y) :
    g.extend ![X, Y] ![Q.ι X Y x] = Q'.ι (φ X) (φ Y) (g.first X Y x) := by
  let y : ∀ i : Fin 1, Q.hom (![X, Y] i.castSucc) (![X, Y] i.succ) :=
    Fin.snoc (fun i ↦ i.elim0) x
  have he : ![Q.ι X Y x] =
      fun i : Fin 1 ↦ Q.ι (![X, Y] i.castSucc) (![X, Y] i.succ) (y i) := by
    funext i
    fin_cases i
    rfl
  rw [he, FunctorComponents.extend_included]
  rfl

private theorem mixedOperation_diagonal {φ : O → O'}
    (g : FunctorComponents (Q := Q) (Q' := Q') φ)
    (T S : C.OneSidedTwistedComplex) (f : HomCochains T S) (i : Fin T.length) (j : Fin S.length)
    (h : ∀ a b, entryWeight a b < entryWeight i j → f a b = 0) :
    mixedOperation g T S f i j = g.first (T.label i) (S.label j) (f i j) := by
  apply Q'.inclusion_injective (φ (T.label i)) (φ (S.label j))
  rw [mixedOperation_included]
  unfold pathSum
  rw [Fintype.sum_eq_single (twoVertex i j)]
  · let v : Fin 2 → Fin (T.length + S.length) := ![leftBlock _ _ i, rightBlock _ _ j]
    have hv : StrictMono v := by
      rw [Fin.strictMono_iff_lt_succ]
      intro e
      obtain rfl := Fin.fin_one_eq_zero e
      exact leftBlock_lt i j
    have hr : Set.range v = (twoVertex i j).val := by
      ext x
      change (∃ a : Fin 2, v a = x) ↔
        x ∈ ({leftBlock T.length S.length i, rightBlock T.length S.length j} :
          Finset (Fin (T.length + S.length)))
      constructor
      · rintro ⟨a, rfl⟩
        fin_cases a
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      · intro h
        rcases mem_insert.mp h with rfl | hx
        · exact ⟨0, rfl⟩
        · obtain rfl := mem_singleton.mp hx
          exact ⟨1, rfl⟩
    rw [← evaluate_eq (joinedComponent g T S) (twoVertex i j) v hv hr]
    have hL : joinedLabel T S ∘ v = ![T.label i, S.label j] := by
      funext a
      fin_cases a
      · exact blockLabels_left _ _ _
      · exact blockLabels_right _ _ _
    change g.extend (joinedLabel T S ∘ v)
      (fun a : Fin 1 ↦ joinedMatrix T S f (v a.castSucc) (v a.succ)) = _
    rw [hL]
    have hentry : (fun a : Fin 1 ↦ joinedMatrix T S f (v a.castSucc) (v a.succ)) =
        ![Q.ι (T.label i) (S.label j) (f i j)] := by
      funext a
      obtain rfl := Fin.fin_one_eq_zero a
      change joinedMatrix T S f (leftBlock _ _ i) (rightBlock _ _ j) = _
      simp [joinedMatrix, leftRightInclusion]
    rw [hentry, components_extend_one]
  · intro P hP
    obtain ⟨e, he⟩ := cross_exists i j P
    obtain ⟨a, ha⟩ := leftBlock_image (P.left e) he.1
    obtain ⟨b, hb⟩ := rightBlock_image (P.right e) he.2
    have hi : i ≤ a := by
      apply (leftBlock _ _).le_iff_le.mp
      rw [ha]
      exact (mem_Icc.mp (P.prop.1 (P.left_mem e))).1
    have hj : b ≤ j := by
      apply (rightBlock _ _).le_iff_le.mp
      rw [hb]
      exact (mem_Icc.mp (P.prop.1 (P.right_mem e))).2
    have hn : a ≠ i ∨ b ≠ j := by
      by_contra! h'
      have he₁ := ha.symm.trans (congrArg (leftBlock T.length S.length) h'.1)
      have he₂ := hb.symm.trans (congrArg (rightBlock T.length S.length) h'.2)
      exact hP (cross_eq_twoVertex i j P e he₁ he₂)
    have hw : entryWeight a b < entryWeight i j := by
      unfold entryWeight
      rcases hn with hn | hn
      · have hia : i < a := hi.lt_of_ne (Ne.symm hn)
        have := a.isLt
        omega
      · have hbj := hj.lt_of_ne hn
        have := a.isLt
        omega
    refine (joinedComponent g T S P.vertex).map_coord_zero e ?_
    change joinedMatrix T S f (P.left e) (P.right e) = 0
    unfold joinedMatrix
    rw [← ha, ← hb, blocks_lr]
    simp [leftRightInclusion, h a b hw]

/-- The Hom cohomology of one-sided twisted complexes in both parities together. -/
abbrev TwistedHomCohomology (T S : C.OneSidedTwistedComplex) :=
  (homDifferential T S).homology (homDifferential_sq T S)

/-- The comparison on twisted Hom cohomology induced by the unary path formula. -/
def mapHomCohomology (F : C.ParityFunctor D) (T S : C.OneSidedTwistedComplex) :
    TwistedHomCohomology T S →ₗ[K] TwistedHomCohomology (map F T) (map F S) :=
  LinearMap.homologyMap (mapHomLinear F T S) (homDifferential_sq T S)
    (homDifferential_sq (map F T) (map F S)) (mapHomLinear_homDifferential F T S)

private def entryEquiv (T S : C.OneSidedTwistedComplex) :
    (∀ i : Fin T.length × Fin S.length, Q.hom (T.label i.1) (S.label i.2)) ≃ₗ[K]
      HomCochains T S where
  toFun x i j := x (i, j)
  invFun x i := x i.1 i.2
  left_inv x := by funext i; cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (F : C.ParityFunctor D)

/-- Quasi-isomorphisms on the Hom spaces between the summands yield a quasi-isomorphism
on the Hom between the twisted complexes. -/
theorem mapHomCohomology_bijective_of_entries (T S : C.OneSidedTwistedComplex)
    (h : ∀ i j, Function.Bijective (F.cohomologyMap (T.label i) (S.label j))) :
    Function.Bijective (mapHomCohomology F T S) := by
  let LC := entryEquiv T S
  let LE := entryEquiv (map F T) (map F S)
  let d := homDifferential T S
  let e := homDifferential (map F T) (map F S)
  let f := mapHomLinear F T S
  have hd : d ∘ₗ d = 0 := homDifferential_sq T S
  have he : e ∘ₗ e = 0 := homDifferential_sq (map F T) (map F S)
  have hf : f ∘ₗ d = e ∘ₗ f := mapHomLinear_homDifferential F T S
  let d' := LC.symm.toLinearMap ∘ₗ d ∘ₗ LC.toLinearMap
  let e' := LE.symm.toLinearMap ∘ₗ e ∘ₗ LE.toLinearMap
  let f' := LE.symm.toLinearMap ∘ₗ f ∘ₗ LC.toLinearMap
  have hd' : d' ∘ₗ d' = 0 := LinearMap.ext fun x ↦ by
    change LC.symm (d (LC (LC.symm (d (LC x))))) = 0
    rw [LC.apply_symm_apply, show d (d (LC x)) = 0 from LinearMap.congr_fun hd _, map_zero]
  have he' : e' ∘ₗ e' = 0 := LinearMap.ext fun x ↦ by
    change LE.symm (e (LE (LE.symm (e (LE x))))) = 0
    rw [LE.apply_symm_apply, show e (e (LE x)) = 0 from LinearMap.congr_fun he _, map_zero]
  have hf' : f' ∘ₗ d' = e' ∘ₗ f' := LinearMap.ext fun x ↦ by
    change LE.symm (f (LC (LC.symm (d (LC x))))) =
      LE.symm (e (LE (LE.symm (f (LC x)))))
    rw [LC.apply_symm_apply, LE.apply_symm_apply]
    exact congrArg LE.symm (LinearMap.congr_fun hf _)
  let I := Fin T.length × Fin S.length
  let weight (p : I) := entryWeight p.1 p.2
  have hb (p : I) : weight p < T.length + S.length := by
    have := p.2.isLt
    unfold weight entryWeight
    omega
  let d₀ (p : I) := C.m.differential (T.label p.1) (S.label p.2)
  let e₀ (p : I) := D.m.differential (F.obj (T.label p.1)) (F.obj (S.label p.2))
  let f₀ (p : I) := F.component.first (T.label p.1) (S.label p.2)
  have hd₀ (p : I) : d₀ p ∘ₗ d₀ p = 0 := C.differential_sq _ _
  have he₀ (p : I) : e₀ p ∘ₗ e₀ p = 0 := D.differential_sq _ _
  have hf₀ (p : I) : f₀ p ∘ₗ d₀ p = e₀ p ∘ₗ f₀ p :=
    LinearMap.ext (F.chain (T.label p.1) (S.label p.2))
  have td : ActsDiagonallyAtFirstWeight weight d' d₀ := by
    unfold ActsDiagonallyAtFirstWeight
    intro p x hx
    change homDifferential T S (LC x) p.1 p.2 = _
    rw [homDifferential_eq_matrix]
    exact mixedOperation_diagonal (φ := id) C.m T S (LC x) p.1 p.2
      (fun i j h ↦ hx (i, j) h)
  have te : ActsDiagonallyAtFirstWeight weight e' e₀ := by
    unfold ActsDiagonallyAtFirstWeight
    intro p x hx
    change homDifferential (map F T) (map F S) (LE x) p.1 p.2 = _
    rw [homDifferential_eq_matrix]
    exact mixedOperation_diagonal (φ := id) D.m (map F T) (map F S) (LE x) p.1 p.2
      (fun i j h ↦ hx (i, j) h)
  have tf : ActsDiagonallyAtFirstWeight weight f' f₀ := by
    unfold ActsDiagonallyAtFirstWeight
    intro p x hx
    change mixedOperation F.component T S (LC x) p.1 p.2 = _
    exact mixedOperation_diagonal F.component T S (LC x) p.1 p.2 (fun i j h ↦ hx (i, j) h)
  have hbij := homologyMap_bijective_of_diagonal weight _ hb d' e' f' hd' he' hf'
    d₀ e₀ f₀ hd₀ he₀ hf₀ td te tf (fun p ↦ h p.1 p.2)
  change Function.Bijective (LinearMap.homologyMap f hd he hf)
  apply (LinearMap.ker_le_range_mappingCone_iff f hd he hf).mp
  let E := LC.prodCongr LE
  have hcomm (x) : E (LinearMap.mappingCone d' e' f' x) =
      LinearMap.mappingCone d e f (E x) := by
    rw [LinearMap.mappingCone_apply, LinearMap.mappingCone_apply]
    apply Prod.ext
    · change LC (-LC.symm (d (LC x.1))) = -(d (LC x.1))
      rw [map_neg, LC.apply_symm_apply]
    · change LE (LE.symm (f (LC x.1)) + LE.symm (e (LE x.2))) =
        f (LC x.1) + e (LE x.2)
      rw [← map_add, LE.apply_symm_apply]
  intro x hx
  have hEx : E.symm x ∈ LinearMap.ker (LinearMap.mappingCone d' e' f') := by
    apply LinearMap.mem_ker.mpr
    apply E.injective
    rw [hcomm, E.apply_symm_apply, map_zero, LinearMap.mem_ker.mp hx]
  obtain ⟨y, hy⟩ := (LinearMap.ker_le_range_mappingCone_iff f' hd' he' hf').mpr hbij hEx
  refine ⟨E y, ?_⟩
  rw [← hcomm, hy, E.apply_symm_apply]

/-- From a quasi-isomorphism on the generator endomorphisms, the unary extension induces
a bijection on Hom cohomology between any two twisted complexes with summands from that object. -/
theorem mapHomCohomology_bijective_of_builtFrom (A : O)
    (hA : Function.Bijective (F.cohomologyMap A A))
    (T S : C.OneSidedTwistedComplex) (hT : T.BuiltFrom A) (hS : S.BuiltFrom A) :
    Function.Bijective (mapHomCohomology F T S) := by
  apply mapHomCohomology_bijective_of_entries
  intro i j
  rw [hT i, hS j]
  exact hA

section Parity

open TauCeti

private theorem homDifferential_isHomogeneous (T S : C.OneSidedTwistedComplex) :
    TauCeti.LinearMap.IsHomogeneous (homDifferential T S)
      (homCochainGrading T S).piece (homCochainGrading T S).piece (1 : ZMod 2) :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ homDifferential_grade T S hf

/-- The parity grading induced by the shifted Hom cochain degrees. -/
def homCohomologyGrading (T S : C.OneSidedTwistedComplex) :
    InternalGrading K (TwistedHomCohomology T S) (ZMod 2) :=
  (homCochainGrading T S).homology (homDifferential_isHomogeneous T S) (homDifferential_sq T S)

/-- Homogeneous twisted cohomology classes have homogeneous cycle representatives. -/
theorem mem_homCohomologyGrading_iff {T S : C.OneSidedTwistedComplex} {p : ZMod 2}
    {a : TwistedHomCohomology T S} :
    a ∈ (homCohomologyGrading T S).piece p ↔
      ∃ f : LinearMap.ker (homDifferential T S), f.val ∈ homPiece T S p ∧
        (homDifferential T S).homologyπ (homDifferential_sq T S) f = a :=
  (homCochainGrading T S).mem_homology_piece_iff _ _

private theorem shift_homCohomology_mem (T S : C.OneSidedTwistedComplex) (s t p : ZMod 2)
    (x : TwistedHomCohomology T S) :
    x ∈ (homCohomologyGrading (T.shiftBy s) (S.shiftBy t)).piece p ↔
      x ∈ (homCohomologyGrading T S).piece (p + t - s) := by
  rw [mem_homCohomologyGrading_iff, mem_homCohomologyGrading_iff]
  change (∃ z : LinearMap.ker (homDifferential T S),
      z.val ∈ homPiece (T.shiftBy s) (S.shiftBy t) p ∧
        (homDifferential T S).homologyπ (homDifferential_sq T S) z = x) ↔ _
  rw [homPiece_shiftBy]

set_option maxHeartbeats 800000 in
/-- Shifting the endpoints reindexes the Hom cohomology pieces by the difference in shifts. -/
def homCohomologyShiftEquiv (T S : C.OneSidedTwistedComplex) (s t p : ZMod 2) :
    (homCohomologyGrading (T.shiftBy s) (S.shiftBy t)).piece p ≃ₗ[K]
      (homCohomologyGrading T S).piece (p + t - s) where
  toFun z := ⟨z.val, (shift_homCohomology_mem T S s t p _).mp z.property⟩
  invFun z := ⟨z.val, (shift_homCohomology_mem T S s t p _).mpr z.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The total cohomology comparison preserves both parity pieces. -/
theorem mapHomCohomology_mem_grade {T S : C.OneSidedTwistedComplex} {p : ZMod 2}
    {x : TwistedHomCohomology T S} (hx : x ∈ (homCohomologyGrading T S).piece p) :
    mapHomCohomology F T S x ∈ (homCohomologyGrading (map F T) (map F S)).piece p := by
  obtain ⟨z, hz, rfl⟩ := mem_homCohomologyGrading_iff.mp hx
  rw [mem_homCohomologyGrading_iff]
  let z' : LinearMap.ker (homDifferential (map F T) (map F S)) :=
    ⟨mapHomLinear F T S z.val,
      LinearMap.map_mem_ker_of_comp_eq _ (mapHomLinear_homDifferential F T S) z.property⟩
  refine ⟨z', mapHomLinear_grade F T S p z.val hz, ?_⟩
  simp only [mapHomCohomology, LinearMap.homologyπ_apply, LinearMap.homologyMap_mk]
  rfl

/-- The comparison on Hom cohomology in one parity. -/
def mapHomCohomologyAt (T S : C.OneSidedTwistedComplex) (p : ZMod 2) :
    (homCohomologyGrading T S).piece p →ₗ[K]
      (homCohomologyGrading (map F T) (map F S)).piece p :=
  ((mapHomCohomology F T S).domRestrict _).codRestrict _ fun x ↦
    mapHomCohomology_mem_grade F x.property

/-- Bijectivity on total twisted Hom cohomology gives bijectivity in each parity. -/
theorem mapHomCohomologyAt_bijective (T S : C.OneSidedTwistedComplex) (p : ZMod 2)
    (h : Function.Bijective (mapHomCohomology F T S)) :
    Function.Bijective (mapHomCohomologyAt F T S p) := by
  constructor
  · intro a b he
    exact Subtype.ext (h.injective (congrArg Subtype.val he))
  · intro b
    obtain ⟨a, ha⟩ := h.surjective b.val
    let G := homCohomologyGrading T S
    let H := homCohomologyGrading (map F T) (map F S)
    have hg : TauCeti.LinearMap.IsHomogeneous (mapHomCohomology F T S)
        G.piece H.piece (0 : ZMod 2) :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hmem ↦ by
        simpa only [add_zero] using mapHomCohomology_mem_grade F hmem
    refine ⟨DirectSum.decompose G.piece a p, Subtype.ext ?_⟩
    change mapHomCohomology F T S (DirectSum.decompose G.piece a p : TwistedHomCohomology T S) =
      b.val
    rw [hg.map_decompose p a, add_zero, ha]
    exact DirectSum.decompose_of_mem_same H.piece b.property

/-- A generator endomorphism quasi-isomorphism gives the comparison in each parity for
complexes with labels in that generator. -/
theorem mapHomCohomologyAt_bijective_of_builtFrom (A : O)
    (hA : Function.Bijective (F.cohomologyMap A A))
    (T S : C.OneSidedTwistedComplex) (hT : T.BuiltFrom A) (hS : S.BuiltFrom A) (p : ZMod 2) :
    Function.Bijective (mapHomCohomologyAt F T S p) :=
  mapHomCohomologyAt_bijective F T S p (mapHomCohomology_bijective_of_builtFrom F A hA T S hT hS)

end Parity

section SingleSummand

/-- Evaluation on the diagonal entry of a one-summand Hom intertwines its differential
with the original category differential. -/
theorem singleCochainEquiv_chain (X Y : O) (s t : ZMod 2) :
    (singleCochainEquiv (C := C) X Y s t).toLinearMap ∘ₗ
        homDifferential (single C X s) (single C Y t) =
      C.m.differential X Y ∘ₗ (singleCochainEquiv (C := C) X Y s t).toLinearMap := by
  apply LinearMap.ext
  intro f
  change homDifferential (single C X s) (single C Y t) f (0 : Fin 1) (0 : Fin 1) =
    C.m.differential X Y (f (0 : Fin 1) (0 : Fin 1))
  rw [homDifferential_eq_matrix]
  refine mixedOperation_diagonal (φ := id) C.m (single C X s) (single C Y t) f
    (0 : Fin 1) (0 : Fin 1) ?_
  intro i j hij
  have hi : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
  have hj : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
  subst i
  subst j
  exact (lt_irrefl _ hij).elim

/-- The original Hom cohomology agrees with the Hom cohomology of the corresponding
one-summand objects. -/
def singleHomCohomologyEquiv (X Y : O) (s t : ZMod 2) :
    TwistedHomCohomology (single C X s) (single C Y t) ≃ₗ[K] C.HomCohomology X Y :=
  (singleCochainEquiv (C := C) X Y s t).homologyEquiv
    (homDifferential_sq _ _) (C.differential_sq X Y) (singleCochainEquiv_chain X Y s t)

private theorem singleHomCohomology_mem (X Y : O) (s t p : ZMod 2)
    (x : TwistedHomCohomology (single C X s) (single C Y t)) :
    singleHomCohomologyEquiv X Y s t x ∈ (C.cohomologyGrading X Y).piece (p + t - s) ↔
      x ∈ (homCohomologyGrading (single C X s) (single C Y t)).piece p := by
  let T := single C X s
  let S := single C Y t
  let e := singleCochainEquiv (C := C) X Y s t
  let E := singleHomCohomologyEquiv (C := C) X Y s t
  let d := homDifferential T S
  let d' := C.m.differential X Y
  have comm (f : HomCochains T S) : e (d f) = d' (e f) :=
    LinearMap.congr_fun (singleCochainEquiv_chain (C := C) X Y s t) f
  let up (z : LinearMap.ker d) : C.Cycles X Y :=
    ⟨e z.val, LinearMap.mem_ker.mpr (by
      rw [← comm, LinearMap.mem_ker.mp z.property, map_zero])⟩
  let down (z : C.Cycles X Y) : LinearMap.ker d :=
    ⟨e.symm z.val, LinearMap.mem_ker.mpr (by
      apply e.injective
      rw [comm, e.apply_symm_apply, LinearMap.mem_ker.mp z.property, map_zero])⟩
  have hclass (z : LinearMap.ker d) :
      E (d.homologyπ (homDifferential_sq T S) z) = C.cohomologyClass X Y (up z) := by
    simp only [LinearMap.homologyπ_apply]
    exact LinearEquiv.homologyEquiv_mk e (homDifferential_sq T S) (C.differential_sq X Y)
      (singleCochainEquiv_chain X Y s t) z
  change E x ∈ _ ↔ _
  rw [C.mem_cohomologyGrading_iff, mem_homCohomologyGrading_iff]
  constructor
  · rintro ⟨z, hz, he⟩
    have hz' : (down z).val ∈ homPiece T S p :=
      (singleCochainEquiv_mem_piece (C := C) X Y s t p _).mp (by rwa [e.apply_symm_apply])
    refine ⟨down z, hz', E.injective ?_⟩
    rw [hclass, show up (down z) = z from Subtype.ext (e.apply_symm_apply z.val)]
    exact he
  · rintro ⟨z, hz, rfl⟩
    exact ⟨up z, (singleCochainEquiv_mem_piece (C := C) X Y s t p _).mpr hz, (hclass z).symm⟩

/-- The parity-(p) Hom of one-summand objects with shifts (s,t) is the original
Hom cohomology in parity (p+t-s). -/
def singleHomCohomologyAtEquiv (X Y : O) (s t p : ZMod 2) :
    (homCohomologyGrading (single C X s) (single C Y t)).piece p ≃ₗ[K]
      (C.cohomologyGrading X Y).piece (p + t - s) where
  toFun z := ⟨singleHomCohomologyEquiv X Y s t z.val,
    (singleHomCohomology_mem X Y s t p _).mpr z.property⟩
  invFun z := ⟨(singleHomCohomologyEquiv X Y s t).symm z.val,
    (singleHomCohomology_mem X Y s t p _).mp
      (by rw [LinearEquiv.apply_symm_apply]; exact z.property)⟩
  left_inv _ := Subtype.ext (LinearEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (LinearEquiv.apply_symm_apply _ _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- An original parity-`n` Hom cohomology class is an even class into the single
target summand shifted by the integer `n`. -/
def singleShiftedHomEquiv (X Y : O) (n : ℤ) :
    (C.cohomologyGrading X Y).piece (n : ZMod 2) ≃ₗ[K]
      (homCohomologyGrading (single C X 0) (single C Y (n : ZMod 2))).piece 0 := by
  let G := C.cohomologyGrading X Y
  have h : G.piece (n : ZMod 2) = G.piece (0 + (n : ZMod 2) - 0) := by
    rw [zero_add, sub_zero]
  exact (LinearEquiv.ofEq _ _ h).trans
    (singleHomCohomologyAtEquiv (C := C) X Y 0 (n : ZMod 2) 0).symm

/-- A cochain between the images of two singleton complexes is specified by its sole entry. -/
def mappedSingleCochainEquiv (X Y : O) (s t : ZMod 2) :
    HomCochains (map F (single C X s)) (map F (single C Y t)) ≃ₗ[K]
      Q'.hom (F.obj X) (F.obj Y) where
  toFun f := f (0 : Fin 1) (0 : Fin 1)
  invFun f _ _ := f
  left_inv f := by
    funext i j
    obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The extended unary map on singleton objects is the original unary component. -/
theorem mapHomLinear_single_entry (X Y : O) (s t : ZMod 2)
    (f : HomCochains (single C X s) (single C Y t)) :
    mappedSingleCochainEquiv F X Y s t (mapHomLinear F (single C X s) (single C Y t) f) =
      F.component.first X Y (singleCochainEquiv X Y s t f) := by
  change mixedOperation F.component (single C X s) (single C Y t) f
      (0 : Fin 1) (0 : Fin 1) =
    F.component.first X Y (f (0 : Fin 1) (0 : Fin 1))
  refine mixedOperation_diagonal F.component (single C X s) (single C Y t) f
    (0 : Fin 1) (0 : Fin 1) ?_
  intro i j hij
  have hi : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
  have hj : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
  subst i
  subst j
  exact (lt_irrefl _ hij).elim

end SingleSummand

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
