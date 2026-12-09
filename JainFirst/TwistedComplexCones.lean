module

public import JainFirst.TwistedComplexHom
public import JainFirst.TwistedComplexShifts
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedComplexShifts

/-!
# Extensions and mapping cones of one-sided twisted complexes

The mixed block of the Maurer–Cartan equation for a two-block object is precisely the
twisted differential of its off-diagonal entry. A closed degree-one entry thus gives an
extension, and a closed degree-zero entry gives a mapping cone after shifting the source.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

universe w u v u' v'

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {C : AInfinityCategory Q} {D : AInfinityCategory Q'}

/-- The empty sum is a one-sided twisted complex. -/
def empty (C : AInfinityCategory Q) : C.OneSidedTwistedComplex where
  length := 0
  label i := i.elim0
  shift i := i.elim0
  δ i _ := i.elim0
  triangular i _ _ := i.elim0
  degree i _ := i.elim0
  equation i _ := i.elim0

private theorem joined_equation (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (hf : homDifferential T S f = 0) (i j : Fin (T.length + S.length)) :
    maurerCartan C (joinedLabel T S) (joinedCochains T S f) i j = 0 := by
  apply (Q.inclusion_injective _ _)
  rw [map_zero]
  change includeMatrix (maurerCartan C (joinedLabel T S) (joinedCochains T S f)) i j = 0
  rw [joined_maurerCartan_included, joined_maurerCartan,
    ← homDifferential_eq_matrix, hf, map_zero]
  unfold blocks
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl

/-- A closed off-diagonal entry of degree one gives a one-sided two-block extension. -/
def extension (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (hgrade : f ∈ homPiece T S 1) (hclosed : homDifferential T S f = 0) :
    C.OneSidedTwistedComplex where
  length := T.length + S.length
  label := joinedLabel T S
  shift := joinedShift T S
  δ := joinedCochains T S f
  triangular := joinedCochains_triangular T S f
  degree i j := by
    have h := joinedCochains_degree T S f 1 hgrade i j
    simpa only [ite_self] using h
  equation := joined_equation T S f hclosed

private theorem even_on_shifted_source (T S : C.OneSidedTwistedComplex) {f : HomCochains T S}
    (h : f ∈ homPiece T S 0) : f ∈ homPiece (T.shiftBy 1) S 1 := by
  apply (mem_homPiece_iff _ _ _ _).mpr
  intro i j
  have hmem := (mem_homPiece_iff T S 0 f).mp h i j
  change f i j ∈ (Q.grading (T.label i) (S.label j)).piece
    (1 + S.shift j - (T.shift i + 1))
  convert hmem using 2
  abel

private theorem homDifferential_shiftBy_source (T S : C.OneSidedTwistedComplex) (s : ZMod 2) :
    homDifferential (T.shiftBy s) S = homDifferential T S := by
  unfold homDifferential
  rfl

/-- The cone on a closed even cochain is the indicated extension of the target by the
shifted source, with the cochain itself in the off-diagonal block. -/
def cone (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (hgrade : f ∈ homPiece T S 0) (hclosed : homDifferential T S f = 0) :
    C.OneSidedTwistedComplex :=
  extension (T.shiftBy 1) S f (even_on_shifted_source T S hgrade)
    (by rwa [homDifferential_shiftBy_source])

private theorem eq_of_data {T S : C.OneSidedTwistedComplex}
    (hLen : T.length = S.length) (hLabel : HEq T.label S.label)
    (hShift : HEq T.shift S.shift) (hDelta : HEq (includeMatrix T.δ) (includeMatrix S.δ)) :
    T = S := by
  cases T with
  | mk n L s δ h₁ h₂ h₃ =>
    cases S with
    | mk m L' s' δ' h₁' h₂' h₃' =>
      dsimp at hLen hLabel hShift hDelta
      subst m
      have hl := eq_of_heq hLabel
      have hs := eq_of_heq hShift
      subst L'
      subst s'
      have hδ : δ = δ' := by
        funext a b
        apply Q.inclusion_injective (L a) (L b)
        exact congrFun (congrFun (eq_of_heq hDelta) a) b
      subst δ'
      rfl

variable (F : C.ParityFunctor D)

/-- The pushforward sends a single shifted summand to the corresponding shifted image. -/
theorem map_single (X : O) (s : ZMod 2) :
    map F (single C X s) = single D (F.obj X) s := by
  apply eq_of_data
  · rfl
  · rfl
  · rfl
  · apply heq_of_eq
    funext i j
    have h : (j : Fin 1) ≤ (i : Fin 1) :=
      le_of_eq ((Fin.fin_one_eq_zero (j : Fin 1)).trans (Fin.fin_one_eq_zero (i : Fin 1)).symm)
    have hz := mapTwisting_triangular F (single C X s) i j h
    exact congrArg (Q'.ι (F.obj X) (F.obj X)) hz

/-- The pushforward commutes with shifts on twisted objects. -/
theorem map_shiftBy (T : C.OneSidedTwistedComplex) (s : ZMod 2) :
    map F (T.shiftBy s) = (map F T).shiftBy s := by
  unfold map shiftBy mapTwisting
  rfl

/-- The unary map is unchanged on the total Hom modules by shifting the source. -/
theorem mapHomLinear_shiftBy_source (T S : C.OneSidedTwistedComplex) (s : ZMod 2) :
    mapHomLinear F (T.shiftBy s) S = mapHomLinear F T S := by
  unfold mapHomLinear mixedOperation
  rfl

/-- The unary path formula sends a closed twisted cochain to a closed twisted cochain. -/
theorem mapHomLinear_closed (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (h : homDifferential T S f = 0) :
    homDifferential (map F T) (map F S) (mapHomLinear F T S f) = 0 := by
  have he := LinearMap.congr_fun (mapHomLinear_homDifferential F T S) f
  change mapHomLinear F T S (homDifferential T S f) = _ at he
  rw [h, map_zero] at he
  exact he.symm

/-- The pushforward preserves two-block extensions, using its unary map on the mixed block. -/
theorem map_extension (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (hf : f ∈ homPiece T S 1) (hc : homDifferential T S f = 0) :
    map F (extension T S f hf hc) =
      extension (map F T) (map F S) (mapHomLinear F T S f)
        (mapHomLinear_grade F T S 1 f hf) (mapHomLinear_closed F T S f hc) := by
  apply eq_of_data
  · rfl
  · exact heq_of_eq (joined_map_label F T S).symm
  · rfl
  · apply heq_of_eq
    let E := extension T S f hf hc
    let f' := mapHomLinear F T S f
    change includeMatrix (mapTwisting F E) = includeMatrix (joinedCochains (map F T) (map F S) f')
    have h₁ : includeMatrix (mapTwisting F E) = pathSum (functorOnPath F E.label)
        (includeMatrix E.δ) :=
      funext fun i ↦ funext fun j ↦ (pathSum_mapTwisting F E i j).symm
    rw [h₁]
    change pathSum (functorOnPath F (joinedLabel T S)) (includeMatrix (joinedCochains T S f)) = _
    rw [joinedCochains_inclusion, joinedCochains_inclusion, joined_mapTwisting]

/-- The pushforward of a chosen cone is the cone on the unary image, as a twisted object. -/
theorem map_cone (T S : C.OneSidedTwistedComplex) (f : HomCochains T S)
    (hf : f ∈ homPiece T S 0) (hc : homDifferential T S f = 0) :
    map F (cone T S f hf hc) =
      cone (map F T) (map F S) (mapHomLinear F T S f)
        (mapHomLinear_grade F T S 0 f hf) (mapHomLinear_closed F T S f hc) := by
  unfold cone
  rw [map_extension]
  apply eq_of_data
  · rfl
  · rfl
  · change HEq (joinedShift (map F (T.shiftBy 1)) (map F S))
      (joinedShift ((map F T).shiftBy 1) (map F S))
    rw [map_shiftBy]
  · apply heq_of_eq
    change includeMatrix (joinedCochains (map F (T.shiftBy 1)) (map F S)
        (mapHomLinear F (T.shiftBy 1) S f)) =
      includeMatrix (joinedCochains ((map F T).shiftBy 1) (map F S)
        (mapHomLinear F T S f))
    rw [joinedCochains_inclusion, joinedCochains_inclusion]
    unfold joinedMatrix
    rw [mapHomLinear_shiftBy_source]
    unfold leftRightInclusion
    rfl

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
