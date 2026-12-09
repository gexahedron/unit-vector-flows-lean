module

public import JainFirst.Unconditional.Marked.Strict.BarBridge
public import JainFirst.TwistedComplexPathSums
import all JainFirst.ParityBarPaths
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity

/-!
# Parity A∞ functors as maps of labelled bar coalgebras

For a category `C` on `Q` (objects `OQ`), labels `ℓ : O → OQ` from a finite type, and functor
components `T` with object map `f`, the labelled families `alongFam ℓ C.m` and `alongComp ℓ T`
give the bar differential `barDiff C ℓ` and the coalgebra map `coalgHom (lTaylor (alongComp ℓ T))`.

* `lTaylor_alongComp_barDiff_word`, `lTaylor_alongFam_coalgHom_word`: on a path word the two
  sides of the letter identity are the source and target sums of the functor equation, read in
  the end-point edge.
* `FunctorLetter`: the letter identity on all path words. A parity functor satisfies it at every
  labelling (`functorLetter_of_parityFunctor`); conversely components with the parity degrees that
  satisfy it at `ℓ = id` are a parity functor (`parityFunctorOfLetter`).
* `functorLetter_intertwines`: the letter identity gives the full intertwining
  `F̂ ∘ D_C = D_D ∘ F̂` on every block of every path word.
-/

public noncomputable section

open scoped TensorProduct BigOperators
open TauCeti ReducedTensorWords
open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.BarPaths
open JainFirst.AInfinityCategory.FunctorComponents

namespace JainFirst.Unconditional.Marked.Strict

universe u uq vq up vp ur vr w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u} [Fintype O] [DecidableEq O]
  {OQ : Type uq} {Q : ParityLinearQuiver.{uq, vq, w} K OQ}
  {OP : Type up} {P : ParityLinearQuiver.{up, vp, w} K OP}

/-- Operations along a labelling. -/
@[expose] def alongFam (ℓ : O → OQ) (m : Q.Operations) : LFam (Q := Q) (P := Q) ℓ ℓ :=
  fun n X ↦ m n (ℓ ∘ X)

/-- Functor components along a labelling. -/
@[expose] def alongComp (ℓ : O → OQ) {f : OQ → OP}
    (T : FunctorComponents (Q := Q) (Q' := P) f) : LFam (Q := Q) (P := P) ℓ (f ∘ ℓ) :=
  fun n X ↦ T n (ℓ ∘ X)

/-- The bar differential of a category along a labelling. -/
abbrev barDiff (C : AInfinityCategory Q) (ℓ : O → OQ) :
    Module.End K (BarWords (Q := Q) ℓ) :=
  coderiv K (lTaylor (alongFam ℓ C.m))

private theorem lTaylor_alongFam_eq_taylor (C : AInfinityCategory Q) (ℓ : O → OQ) :
    lTaylor (alongFam ℓ C.m) = BarPaths.taylor C ℓ := rfl

/-- Read an ambient value of the end-point Hom of `f ∘ ℓ ∘ X` as an edge letter. -/
@[expose] def jOut (ℓ : O → OQ) (f : OQ → OP) {n : ℕ} (X : Fin (n + 1) → O) :
    P.ambient →ₗ[K] Edges (Q := P) (f ∘ ℓ) :=
  edgeIn (f ∘ ℓ) (X 0, X (Fin.last n)) ∘ₗ P.π (f (ℓ (X 0))) (f (ℓ (X (Fin.last n))))

section Edges

variable {ℓ : O → OQ}

omit [CharP K 2] [Fintype O] in
theorem edgeIn_self (e : O × O) (v : EdgeHom (Q := Q) ℓ e) : edgeIn (Q := Q) ℓ e v e = v := by
  simp [edgeIn]

omit [CharP K 2] [Fintype O] in
theorem edgeIn_eq_edgeIn {e e' : O × O} (h : e = e') (v : EdgeHom (Q := Q) ℓ e) :
    edgeIn (Q := Q) ℓ e v = edgeIn ℓ e' (edgeIn ℓ e v e') := by
  subst h
  rw [edgeIn_self]

omit [CharP K 2] [Fintype O] in
theorem edgeIn_apply_eq {e e' : O × O} (h : e = e') (v : EdgeHom (Q := Q) ℓ e) :
    edgeIn (Q := Q) ℓ e v e' = Q.π (ℓ e'.1) (ℓ e'.2) (Q.ι (ℓ e.1) (ℓ e.2) v) := by
  subst h
  rw [edgeIn_self, Q.π_ι]

omit [CharP K 2] [Fintype O] in
theorem jOut_ι {f : OQ → OP} {n : ℕ} (X : Fin (n + 1) → O) {e : O × O}
    (h : e = (X 0, X (Fin.last n))) (v : P.hom (f (ℓ e.1)) (f (ℓ e.2))) :
    jOut ℓ f X (P.ι _ _ v) = edgeIn (Q := P) (f ∘ ℓ) e v := by
  rw [edgeIn_eq_edgeIn h, edgeIn_apply_eq h]
  rfl

end Edges

section Source

variable (C : AInfinityCategory Q) (ℓ : O → OQ) {f : OQ → OP}
  (T : FunctorComponents (Q := Q) (Q' := P) f)

omit [Fintype O] [DecidableEq O] in
private theorem sourceTerm_eq {n : ℕ} (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X)
    (b : AInfinityBlock n) :
    let y := C.m b.length (ℓ ∘ b.innerPath X)
      (b.innerTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x)
    T.extend (b.outerPath (ℓ ∘ X))
        (b.replaceInputs (fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j))
          (C.m.extend (b.innerPath (ℓ ∘ X))
            (b.innerInputs (fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j))))) =
      P.ι (f (ℓ (b.outerPath X 0))) (f (ℓ (b.outerPath X (Fin.last b.outerArity))))
        (T b.outerArity (ℓ ∘ b.outerPath X)
          (b.replaceTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x y)) := by
  intro y
  have hi := b.map_innerTuple X (fun a c ↦ Q.ι (ℓ a) (ℓ c)) x
  have ho := b.map_replaceTuple X (fun a c ↦ Q.ι (ℓ a) (ℓ c)) x y
  have he := C.m.extend_included (ℓ ∘ b.innerPath X)
    (b.innerTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x)
  dsimp only [Function.comp_apply] at he
  change T.extend (ℓ ∘ b.outerPath X)
    (b.replaceInputs _ (C.m.extend (ℓ ∘ b.innerPath X) (b.innerInputs _))) = _
  rw [← hi, he, ← ho]
  exact T.extend_included (ℓ ∘ b.outerPath X)
    (b.replaceTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x y)

/-- The source side of the letter identity is the source sum of the functor equation. -/
theorem lTaylor_alongComp_barDiff_word {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q) ℓ X) :
    lTaylor (alongComp ℓ T) (barDiff C ℓ (word ℓ hn X x)) =
      jOut ℓ f X (T.sourceSum C (ℓ ∘ X) fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j)) := by
  rw [barDiff, lTaylor_alongFam_eq_taylor, ← BarPaths.differential, differential_word, map_sum, sourceSum]
  simp only [map_sum]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  have h := sourceTerm_eq C ℓ T X x ⟨d.succ, p⟩
  simp only at h
  rw [lTaylor_word]
  refine Eq.trans ?_ (congrArg (jOut ℓ f X) h).symm
  rw [jOut_ι X (AInfinityBlock.outer_endpoints ⟨d.succ, p⟩ X)]
  rfl

end Source

section Target

variable {OR : Type ur} {R : ParityLinearQuiver.{ur, vr, w} K OR}

/-- The block of a decomposition, as a block of the original path (same as the private
`FunctorComponents.block`). -/
@[expose] def cutBlock {n k : ℕ} (c : Cuts n k) (i : Fin k) : AInfinityBlock n :=
  ⟨⟨(c.val i.succ : ℕ) - c.val i.castSucc, by
    have := (c.val i.succ).isLt
    omega⟩, ⟨c.val i.castSucc, by
    change (c.val i.castSucc : ℕ) < n - ((c.val i.succ : ℕ) - c.val i.castSucc) + 1
    have h₁ := (c.val i.succ).isLt
    have h₂ := (c.val i.castSucc).isLt
    omega⟩⟩

omit [CharP K 2] [Fintype O] [DecidableEq O] in
theorem block_endpoints {n k : ℕ} (c : Cuts n (k + 1)) (X : Fin (n + 1) → O) (i : Fin (k + 1)) :
    ((cutBlock c i).innerPath X 0, (cutBlock c i).innerPath X (Fin.last (cutBlock c i).length)) =
      edge (X ∘ c.1) i := by
  have h := cuts_val_lt c (Fin.castSucc_lt_succ (i := i))
  apply Prod.ext <;> apply congrArg X <;> apply Fin.ext
  · change (c.1 i.castSucc : ℕ) + 0 = c.1 i.castSucc
    rfl
  · change (c.1 i.castSucc : ℕ) + ((c.1 i.succ : ℕ) - c.1 i.castSucc) = c.1 i.succ
    omega

omit [CharP K 2] in
/-- A block of a path word, after a labelled Taylor map, as a letter on an edge of `X ∘ c`. -/
theorem lTaylor_block {ℓ : O → OQ} {ℓ' : O → OP} (T : LFam (Q := Q) (P := P) ℓ ℓ') {n k : ℕ}
    (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X) (c : Cuts n (k + 1)) (i : Fin (k + 1)) :
    lTaylor T (subword K (letters ℓ X x) (c.1 i.castSucc) ((c.1 i.succ : ℕ) - c.1 i.castSucc)) =
      edgeIn ℓ' ((cutBlock c i).innerPath X 0, (cutBlock c i).innerPath X (Fin.last (cutBlock c i).length))
        (T (cutBlock c i).length ((cutBlock c i).innerPath X)
          ((cutBlock c i).innerTuple (H := fun a b ↦ ↑(Q.hom (ℓ a) (ℓ b))) X x)) := by
  have hb : 0 < (cutBlock c i).length := by
    have := cuts_val_lt c (Fin.castSucc_lt_succ (i := i))
    change 0 < (c.1 i.succ : ℕ) - c.1 i.castSucc
    omega
  change lTaylor T (subword K (letters ℓ X x) (cutBlock c i).start (cutBlock c i).length) = _
  rw [subword_eq_word ℓ X x (cutBlock c i) hb, lTaylor_word]

omit [CharP K 2] in
/-- The coalgebra expansion of a path word, as path words on the coarsened paths. -/
theorem coalgHom_lTaylor_word {ℓ : O → OQ} {ℓ' : O → OP} (T : LFam (Q := Q) (P := P) ℓ ℓ')
    {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X) :
    coalgHom K (lTaylor T) (word ℓ hn X x) =
      ∑ k : Fin n, ∑ c : Cuts n (k.1 + 1), word ℓ' k.1.succ_pos (X ∘ c.1) fun i ↦
        lTaylor T (subword K (letters ℓ X x) (c.1 i.castSucc)
          ((c.1 i.succ : ℕ) - c.1 i.castSucc)) (edge (X ∘ c.1) i) := by
  rw [word, of_tprod_eq_subword K hn, coalgHom_subword_eq_sum_cuts]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [cutWord, word]
  refine of_tprod_congr K _ _ rfl fun i ↦ ?_
  rw [Fin.cast_eq_self, letters, lTaylor_block T X x c i]
  exact edgeIn_eq_edgeIn (block_endpoints c X i) _

omit [CharP K 2] in
/-- A Taylor map after a coalgebra expansion keeps the end points of path words. -/
theorem endpointLocal_lTaylor_comp_coalgHom {ℓ : O → OQ} {ℓ' : O → OP} {ℓ'' : O → OR}
    (S : LFam (Q := P) (P := R) ℓ' ℓ'') (T : LFam (Q := Q) (P := P) ℓ ℓ') :
    EndpointLocal (lTaylor S ∘ₗ coalgHom K (lTaylor T)) := by
  intro n hn X x
  have hmem : (lTaylor S ∘ₗ coalgHom K (lTaylor T)) (word ℓ hn X x) ∈
      LinearMap.range (edgeIn (Q := R) ℓ'' (X 0, X (Fin.last n))) := by
    rw [LinearMap.comp_apply, coalgHom_lTaylor_word, map_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    rw [lTaylor_word]
    have he : ((X ∘ c.1) 0, (X ∘ c.1) (Fin.last (k.1 + 1))) = (X 0, X (Fin.last n)) := by
      simp only [Function.comp_apply, c.2.2.1, c.2.2.2]
    rw [edgeIn_eq_edgeIn he]
    exact LinearMap.mem_range_self _ _
  obtain ⟨v, hv⟩ := hmem
  rw [← hv, edgeIn_self]

omit [CharP K 2] [Fintype O] [DecidableEq O] in
private theorem innerTerm_eq (ℓ : O → OQ) {f : OQ → OP}
    (T : FunctorComponents (Q := Q) (Q' := P) f) {n : ℕ} (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q) ℓ X) (b : AInfinityBlock n) :
    T.extend (b.innerPath (ℓ ∘ X))
        (b.innerInputs (fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j))) =
      P.ι (f (ℓ (b.innerPath X 0))) (f (ℓ (b.innerPath X (Fin.last b.length))))
        (T b.length (ℓ ∘ b.innerPath X)
          (b.innerTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x)) := by
  have hi := b.map_innerTuple X (fun a c ↦ Q.ι (ℓ a) (ℓ c)) x
  change T.extend (ℓ ∘ b.innerPath X) (b.innerInputs _) = _
  rw [← hi]
  exact T.extend_included (ℓ ∘ b.innerPath X)
    (b.innerTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x)

/-- The target side of the letter identity is the target sum of the functor equation. -/
theorem lTaylor_alongFam_coalgHom_word (D : AInfinityCategory P) (ℓ : O → OQ) {f : OQ → OP}
    (T : FunctorComponents (Q := Q) (Q' := P) f) {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : Tuple (Q := Q) ℓ X) :
    lTaylor (alongFam (f ∘ ℓ) D.m) (coalgHom K (lTaylor (alongComp ℓ T)) (word ℓ hn X x)) =
      jOut ℓ f X (T.targetSum D (ℓ ∘ X) fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j)) := by
  rw [coalgHom_lTaylor_word, map_sum, targetSum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [lTaylor_word, ParityLinearQuiver.Operations.extend_apply]
  have he : ((X ∘ c.1) 0, (X ∘ c.1) (Fin.last (k.1 + 1))) = (X 0, X (Fin.last n)) := by
    simp only [Function.comp_apply, c.2.2.1, c.2.2.2]
  refine Eq.trans ?_ (jOut_ι (ℓ := ℓ) (f := f) X he _).symm
  congr 1
  change D.m (k.1 + 1) (f ∘ (ℓ ∘ X) ∘ c.1) _ = D.m (k.1 + 1) (f ∘ (ℓ ∘ X) ∘ c.1) _
  congr 1
  funext i
  rw [innerTerm_eq ℓ T X x (block c i)]
  change _ = P.π _ _ (P.ι _ _ (T (cutBlock c i).length (ℓ ∘ (cutBlock c i).innerPath X)
    ((cutBlock c i).innerTuple (H := fun a c ↦ ↑(Q.hom (ℓ a) (ℓ c))) X x)))
  rw [lTaylor_block (alongComp ℓ T) X x c i, edgeIn_apply_eq (block_endpoints c X i)]
  rfl

end Target

section Equations

/-- The letter identity of functor components along a labelling, on all path words. -/
@[expose] def FunctorLetter (C : AInfinityCategory Q) (D : AInfinityCategory P) (ℓ : O → OQ)
    {f : OQ → OP} (T : FunctorComponents (Q := Q) (Q' := P) f) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X),
    lTaylor (alongComp ℓ T) (barDiff C ℓ (word ℓ hn X x)) =
      lTaylor (alongFam (f ∘ ℓ) D.m) (coalgHom K (lTaylor (alongComp ℓ T)) (word ℓ hn X x))

omit [CharP K 2] [Fintype O] [DecidableEq O] in
theorem ι_mem_range_of_eq {g : O → OP} {e e' : O × O} (h : e = e')
    (v : P.hom (g e.1) (g e.2)) : P.ι (g e.1) (g e.2) v ∈ LinearMap.range (P.ι (g e'.1) (g e'.2)) := by
  subst h
  exact LinearMap.mem_range_self _ _

variable (C : AInfinityCategory Q) (D : AInfinityCategory P) (ℓ : O → OQ) {f : OQ → OP}
  (T : FunctorComponents (Q := Q) (Q' := P) f)

omit [Fintype O] [DecidableEq O] in
theorem sourceSum_mem {n : ℕ} (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X) :
    T.sourceSum C (ℓ ∘ X) (fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j)) ∈
      LinearMap.range (P.ι (f (ℓ (X 0))) (f (ℓ (X (Fin.last n))))) := by
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.sum_mem _ fun p _ ↦ ?_
  have h := sourceTerm_eq C ℓ T X x ⟨d.succ, p⟩
  simp only at h
  rw [h]
  exact ι_mem_range_of_eq (g := f ∘ ℓ) (AInfinityBlock.outer_endpoints ⟨d.succ, p⟩ X) _

omit [Fintype O] [DecidableEq O] in
theorem targetSum_mem {n : ℕ} (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X) :
    T.targetSum D (ℓ ∘ X) (fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j)) ∈
      LinearMap.range (P.ι (f (ℓ (X 0))) (f (ℓ (X (Fin.last n))))) := by
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun c _ ↦ ?_
  rw [ParityLinearQuiver.Operations.extend_apply]
  have he : ((X ∘ c.1) 0, (X ∘ c.1) (Fin.last (k.1 + 1))) = (X 0, X (Fin.last n)) := by
    simp only [Function.comp_apply, c.2.2.1, c.2.2.2]
  exact ι_mem_range_of_eq (g := f ∘ ℓ) he _

omit [CharP K 2] [Fintype O] in
theorem eq_of_jOut_eq {n : ℕ} (X : Fin (n + 1) → O) {s t : P.ambient}
    (hs : s ∈ LinearMap.range (P.ι (f (ℓ (X 0))) (f (ℓ (X (Fin.last n))))))
    (ht : t ∈ LinearMap.range (P.ι (f (ℓ (X 0))) (f (ℓ (X (Fin.last n))))))
    (h : jOut ℓ f X s = jOut ℓ f X t) : s = t := by
  obtain ⟨u, rfl⟩ := hs
  obtain ⟨v, rfl⟩ := ht
  have h' : edgeIn (Q := P) (f ∘ ℓ) (X 0, X (Fin.last n)) u =
      edgeIn (Q := P) (f ∘ ℓ) (X 0, X (Fin.last n)) v := by
    simpa only [jOut, LinearMap.comp_apply, P.π_ι] using h
  have h'' := congrFun h' (X 0, X (Fin.last n))
  rw [edgeIn_self, edgeIn_self] at h''
  rw [h'']

/-- The letter identity is the family of functor equations in their sum form. -/
theorem functorLetter_iff : FunctorLetter C D ℓ T ↔
    ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O) (x : Tuple (Q := Q) ℓ X),
      T.sourceSum C (ℓ ∘ X) (fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j)) =
        T.targetSum D (ℓ ∘ X) (fun j ↦ Q.ι (ℓ (X j.castSucc)) (ℓ (X j.succ)) (x j)) := by
  constructor
  · intro h n hn X x
    have e := h n hn X x
    rw [lTaylor_alongComp_barDiff_word, lTaylor_alongFam_coalgHom_word] at e
    exact eq_of_jOut_eq ℓ X (sourceSum_mem C ℓ T X x) (targetSum_mem D ℓ T X x) e
  · intro h n hn X x
    rw [lTaylor_alongComp_barDiff_word, lTaylor_alongFam_coalgHom_word, h n hn X x]

/-- Every parity functor satisfies the letter identity along every labelling. -/
theorem functorLetter_of_parityFunctor (F : C.ParityFunctor D) :
    FunctorLetter C D ℓ F.component := by
  rw [functorLetter_iff]
  intro n _ X x
  exact OneSidedTwistedComplex.sourceSum_eq_targetSum F (ℓ ∘ X) x

end Equations


section Construct

variable {Q₀ : ParityLinearQuiver.{u, vq, w} K O} (C : AInfinityCategory Q₀)
  (D : AInfinityCategory P) {f : O → OP} (T : FunctorComponents (Q := Q₀) (Q' := P) f)

omit [CharP K 2] [Fintype O] [DecidableEq O] in
private theorem extend_first' (X Y : O) (x : Q₀.hom X Y) :
    T.extend ![X, Y] ![Q₀.ι X Y x] = P.ι (f X) (f Y) (T.first X Y x) := by
  let a : ∀ e : Fin 1, Q₀.hom (![X, Y] e.castSucc) (![X, Y] e.succ) :=
    Fin.snoc (fun e ↦ e.elim0) x
  have h : ![Q₀.ι X Y x] =
      fun e : Fin 1 ↦ Q₀.ι (![X, Y] e.castSucc) (![X, Y] e.succ) (a e) := by
    funext e
    fin_cases e
    rfl
  rw [h, FunctorComponents.extend_included]
  rfl

omit [CharP K 2] [Fintype O] [DecidableEq O] in
private theorem extend_second' (X Y Z : O) (x : Q₀.hom X Y) (y : Q₀.hom Y Z) :
    T.extend ![X, Y, Z] ![Q₀.ι X Y x, Q₀.ι Y Z y] = P.ι (f X) (f Z) (T.second x y) := by
  let a : ∀ e : Fin 2, Q₀.hom (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) :=
    Fin.cons x (Fin.snoc (fun e ↦ e.elim0) y)
  have h : ![Q₀.ι X Y x, Q₀.ι Y Z y] =
      fun e : Fin 2 ↦ Q₀.ι (![X, Y, Z] e.castSucc) (![X, Y, Z] e.succ) (a e) := by
    funext e
    fin_cases e <;> rfl
  rw [h, FunctorComponents.extend_included]
  rfl

omit [Fintype O] [DecidableEq O] in
private theorem sourceTerm_eq' {n : ℕ} {X : Fin (n + 1) → O} {b : AInfinityBlock n}
    {x : Fin n → Q₀.ambient} {I : Fin (b.length + 1) → O} {J : Fin (b.outerArity + 1) → O}
    {y : Fin b.length → Q₀.ambient} {z : Q₀.ambient → Fin b.outerArity → Q₀.ambient}
    (hi : b.innerPath X = I) (hj : b.outerPath X = J)
    (hy : b.innerInputs x = y) (hz : ∀ a, b.replaceInputs x a = z a) :
    T.extend (b.outerPath X) (b.replaceInputs x (C.m.extend (b.innerPath X) (b.innerInputs x))) =
      T.extend J (z (C.m.extend I y)) := by
  rw [hi, hj, hy, hz]

omit [Fintype O] [DecidableEq O] in
private theorem sourceSum_one' (X Y : O) (a : Q₀.ambient) :
    T.sourceSum C ![X, Y] ![a] = T.extend ![X, Y] ![C.m.extend ![X, Y] ![a]] := by
  unfold FunctorComponents.sourceSum
  rw [Fin.sum_univ_one]
  let term (b : AInfinityBlock 1) :=
    T.extend (b.outerPath ![X, Y])
      (b.replaceInputs ![a] (C.m.extend (b.innerPath ![X, Y]) (b.innerInputs ![a])))
  change (∑ p : Fin 1, term ⟨1, p⟩) = _
  rw [Fin.sum_univ_one]
  refine sourceTerm_eq' C T (n := 1) (b := ⟨1, 0⟩) (I := ![X, Y]) (J := ![X, Y])
    (y := ![a]) (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
  all_goals
    try intro a
    funext e
    fin_cases e <;> rfl

omit [Fintype O] [DecidableEq O] in
private theorem sourceSum_two' (X Y Z : O) (a b : Q₀.ambient) :
    T.sourceSum C ![X, Y, Z] ![a, b] =
      T.extend ![X, Y, Z] ![C.m.extend ![X, Y] ![a], b] +
      T.extend ![X, Y, Z] ![a, C.m.extend ![Y, Z] ![b]] +
      T.extend ![X, Z] ![C.m.extend ![X, Y, Z] ![a, b]] := by
  unfold FunctorComponents.sourceSum
  rw [Fin.sum_univ_two]
  let term (c : AInfinityBlock 2) :=
    T.extend (c.outerPath ![X, Y, Z])
      (c.replaceInputs ![a, b] (C.m.extend (c.innerPath ![X, Y, Z]) (c.innerInputs ![a, b])))
  change ((∑ p : Fin 2, term ⟨1, p⟩) + ∑ p : Fin 1, term ⟨2, p⟩) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine sourceTerm_eq' C T (n := 2) (b := ⟨1, 0⟩) (I := ![X, Y]) (J := ![X, Y, Z])
      (y := ![a]) (z := fun a ↦ ![a, b]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext e
      fin_cases e <;> rfl
  · refine sourceTerm_eq' C T (n := 2) (b := ⟨1, 1⟩) (I := ![Y, Z]) (J := ![X, Y, Z])
      (y := ![b]) (z := fun c ↦ ![a, c]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext e
      fin_cases e <;> rfl
  · refine sourceTerm_eq' C T (n := 2) (b := ⟨2, 0⟩) (I := ![X, Y, Z]) (J := ![X, Z])
      (y := ![a, b]) (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
    all_goals
      try intro a
      funext e
      fin_cases e <;> rfl

omit [CharP K 2] [Fintype O] [DecidableEq O] in
private theorem cuts_one_unique' {n : ℕ} (c d : Cuts n 1) : c = d := by
  apply Subtype.ext
  funext e
  fin_cases e
  · exact c.prop.2.1.trans d.prop.2.1.symm
  · exact c.prop.2.2.trans d.prop.2.2.symm

omit [CharP K 2] [Fintype O] [DecidableEq O] in
private theorem cuts_two_unique' (c : Cuts 2 2) : c.val = id := by
  funext e
  fin_cases e
  · exact c.prop.2.1
  · have h₁ : c.val 0 < c.val 1 := c.prop.1 (by decide)
    have h₂ : c.val 1 < c.val 2 := c.prop.1 (by decide)
    have h₀ : c.val 0 = 0 := c.prop.2.1
    have h₃ : c.val 2 = 2 := c.prop.2.2
    rw [h₀] at h₁
    rw [h₃] at h₂
    apply Fin.ext
    change (c.val 1 : ℕ) = 1
    change 0 < (c.val 1 : ℕ) at h₁
    change (c.val 1 : ℕ) < 2 at h₂
    omega
  · exact c.prop.2.2

omit [Fintype O] [DecidableEq O] in
private theorem targetSum_one' (X Y : O) (a : Q₀.ambient) :
    T.targetSum D ![X, Y] ![a] = D.m.extend ![f X, f Y] ![T.extend ![X, Y] ![a]] := by
  let c : Cuts 1 1 := ⟨id, strictMono_id, rfl, rfl⟩
  unfold FunctorComponents.targetSum
  rw [Fin.sum_univ_one]
  let term (d : Cuts 1 1) :=
    D.m.extend (f ∘ ![X, Y] ∘ d.val) (fun e ↦
      T.extend ((block d e).innerPath ![X, Y]) ((block d e).innerInputs ![a]))
  change (∑ d, term d) = _
  rw [Fintype.sum_eq_single c fun d hd ↦ (hd (cuts_one_unique' d c)).elim]
  unfold term
  have h : f ∘ ![X, Y] ∘ c.val = ![f X, f Y] := by
    funext e
    fin_cases e <;> rfl
  rw [h]
  congr 1
  funext e
  fin_cases e
  congr 1
  · congr 1
    funext a
    fin_cases a <;> rfl
  · funext a
    fin_cases a
    rfl

omit [Fintype O] [DecidableEq O] in
private theorem targetSum_two' (X Y Z : O) (a b : Q₀.ambient) :
    T.targetSum D ![X, Y, Z] ![a, b] =
      D.m.extend ![f X, f Z] ![T.extend ![X, Y, Z] ![a, b]] +
      D.m.extend ![f X, f Y, f Z] ![T.extend ![X, Y] ![a], T.extend ![Y, Z] ![b]] := by
  let c : Cuts 2 1 :=
    ⟨![0, 2], by rw [Fin.strictMono_iff_lt_succ]; intro e; fin_cases e; decide, rfl, rfl⟩
  let d : Cuts 2 2 := ⟨id, strictMono_id, rfl, rfl⟩
  unfold FunctorComponents.targetSum
  rw [Fin.sum_univ_two]
  let term {k : ℕ} (z : Cuts 2 k) :=
    D.m.extend (f ∘ ![X, Y, Z] ∘ z.val) (fun e ↦
      T.extend ((block z e).innerPath ![X, Y, Z]) ((block z e).innerInputs ![a, b]))
  change ((∑ z : Cuts 2 1, term z) + ∑ z : Cuts 2 2, term z) = _
  rw [Fintype.sum_eq_single c (fun x hx ↦ (hx (cuts_one_unique' x c)).elim)]
  rw [Fintype.sum_eq_single d (fun x hx ↦ (hx (Subtype.ext (cuts_two_unique' x))).elim)]
  unfold term
  refine congrArg₂ (· + ·) ?_ ?_
  · have h : f ∘ ![X, Y, Z] ∘ c.val = ![f X, f Z] := by
      funext e
      fin_cases e <;> rfl
    rw [h]
    congr 1
    funext e
    fin_cases e
    congr 1
    · congr 1
      funext a
      fin_cases a <;> rfl
    · funext a
      fin_cases a <;> rfl
  · have h : f ∘ ![X, Y, Z] ∘ d.val = ![f X, f Y, f Z] := by
      funext e
      fin_cases e <;> rfl
    rw [h]
    congr 1
    funext e
    fin_cases e
    all_goals
      congr 1
      · congr 1
        funext a
        fin_cases a <;> rfl
      · funext a
        fin_cases a
        rfl

/-- Functor components with the parity degrees satisfying the letter identity along the
identity labelling are a parity A∞ functor. -/
@[expose] def parityFunctorOfLetter
    (hdeg : ∀ {n : ℕ} (_ : 0 < n) (X : Fin (n + 1) → O) (p : Fin n → ZMod 2)
      (x : ∀ i : Fin n, Q₀.hom (X i.castSucc) (X i.succ)),
      (∀ i, x i ∈ (Q₀.grading (X i.castSucc) (X i.succ)).piece (p i)) →
        T n X x ∈ (P.grading (f (X 0)) (f (X (Fin.last n)))).piece ((∑ i, p i) + (1 - n : ZMod 2)))
    (h : FunctorLetter C D id T) : C.ParityFunctor D where
  obj := f
  component := T
  degree hn X p x hx := hdeg hn X p x hx
  chain X Y x := by
    have e := (functorLetter_iff C D id T).mp h 1 Nat.one_pos ![X, Y]
      (Fin.snoc (fun e ↦ e.elim0) x)
    replace e : T.sourceSum C ![X, Y] ![Q₀.ι X Y x] = T.targetSum D ![X, Y] ![Q₀.ι X Y x] := by
      convert e using 2
      all_goals first
        | rfl
        | (funext j; fin_cases j; rfl)
    rw [sourceSum_one', targetSum_one'] at e
    simp only [ParityLinearQuiver.Operations.extend_one, extend_first'] at e
    exact P.inclusion_injective _ _ e
  binary X Y Z x y := by
    have e := (functorLetter_iff C D id T).mp h 2 two_pos ![X, Y, Z]
      (Fin.cons x (Fin.snoc (fun e ↦ e.elim0) y))
    replace e : T.sourceSum C ![X, Y, Z] ![Q₀.ι X Y x, Q₀.ι Y Z y] =
        T.targetSum D ![X, Y, Z] ![Q₀.ι X Y x, Q₀.ι Y Z y] := by
      convert e using 2
      all_goals first
        | rfl
        | (funext j; fin_cases j <;> rfl)
    rw [sourceSum_two', targetSum_two'] at e
    simp only [ParityLinearQuiver.Operations.extend_one, ParityLinearQuiver.Operations.extend_two,
      extend_first', extend_second', ← map_add] at e
    have e' := P.inclusion_injective _ _ e
    rw [← e']
    abel
  higher {n} hn X x := (functorLetter_iff C D id T).mp h n (by omega) X x

theorem parityFunctorOfLetter_obj (hdeg) (h : FunctorLetter C D id T) :
    (parityFunctorOfLetter C D T hdeg h).obj = f := rfl

theorem parityFunctorOfLetter_component (hdeg) (h : FunctorLetter C D id T) :
    (parityFunctorOfLetter C D T hdeg h).component = T := rfl

end Construct

end JainFirst.Unconditional.Marked.Strict
