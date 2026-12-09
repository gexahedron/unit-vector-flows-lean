module

public import JainFirst.TwistedTransportCategory
public import JainFirst.Floer.V4.Envelope
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedTransportCategory
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity
import all JainFirst.Floer.V4.Envelope

/-!
# Twisted extensions of a composite with a strict functor

Let `I : C₁ → C₂` be a parity functor whose components vanish outside arity one, and let
`F : C₁ → C₃`, `G : C₂ → C₃` be parity functors with `F.obj = G.obj ∘ I.obj` and
`Fₙ(x₁, …, xₙ) = Gₙ(I₁ x₁, …, I₁ xₙ)` in every positive arity. Then the extensions to
one-sided twisted complexes satisfy, literally,

* `map F T = map G (map I T)`;
* `mapHomLinear F T S f = mapHomLinear G (map I T) (map I S) (mapHomLinear I T S f)`.

`Marked.unitPreservingHomotopy_of_comp_first` is the general statement that a functor whose
unary component factors through two unit-preserving functors preserves units, and
`Marked.twistedUnitPreserving_of_comp` combines it with the two identities above.
-/

public noncomputable section

open Finset

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.AInfinityCategory.FunctorComponents

universe u v u' v' w

variable {K : Type w} [CommRing K] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {φ : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') φ)

/-- The arity-one component on an arbitrary path of length one is the unary map. -/
theorem component_one_eq_first (X : Fin 2 → O)
    (x : ∀ j : Fin 1, Q.hom (X j.castSucc) (X j.succ)) :
    g 1 X x = g.first (X 0) (X 1) (x 0) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, X = ![a, b] := ⟨X 0, X 1, by funext i; fin_cases i <;> rfl⟩
  rw [first_apply]
  apply congrArg
  funext j
  fin_cases j
  rfl

/-- The ambient extension in arity one is the included unary map. -/
theorem extend_one_eq (X : Fin 2 → O) (z : Fin 1 → Q.ambient) :
    g.extend X z = Q'.ι (φ (X 0)) (φ (X (Fin.last 1)))
      (g.first (X 0) (X 1) (Q.π (X 0) (X 1) (z 0))) := by
  simp only [extend, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply]
  rw [component_one_eq_first]
  rfl

/-- Components vanishing outside arity one (the components of a strict comparison). -/
@[expose] def HigherVanish : Prop := ∀ n : ℕ, n ≠ 1 → ∀ X : Fin (n + 1) → O, g n X = 0

variable {g}

theorem extend_eq_zero_of_ne_one (hg : HigherVanish g) {n : ℕ} (hn : n ≠ 1)
    (X : Fin (n + 1) → O) (z : Fin n → Q.ambient) : g.extend X z = 0 := by
  simp [extend, hg n hn X]

end JainFirst.AInfinityCategory.FunctorComponents

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open FunctorComponents

section Components

universe u v u' v' w

variable {K : Type w} [CommRing K] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u', v', w} K O'}
  {φ : O → O'} {g : FunctorComponents (Q := Q) (Q' := Q') φ}

/-- For components vanishing outside arity one, the path sum of a strictly upper triangular
matrix is the unary map applied entrywise. -/
private theorem pathSum_of_higherVanish (hg : HigherVanish g) {l : ℕ} (label : Fin l → O)
    (x : Fin l → Fin l → Q.ambient) (hx : ∀ i j, j ≤ i → x i j = 0) (a b : Fin l) :
    pathSum (fun {_} v ↦ g.extend (label ∘ v)) x a b =
      Q'.ι (φ (label a)) (φ (label b))
        (g.first (label a) (label b) (Q.π (label a) (label b) (x a b))) := by
  rw [pathSum_eq_raw _ x hx a b]
  have hl : 0 < l := a.pos
  rw [Finset.sum_eq_single (⟨0, hl⟩ : Fin l)]
  · rw [Fintype.sum_unique]
    change g.extend (label ∘ path a b default) _ = _
    rw [extend_one_eq]
    rfl
  · intro k _ hk
    refine Finset.sum_eq_zero fun mid _ ↦ ?_
    apply extend_eq_zero_of_ne_one hg
    intro h
    apply hk
    apply Fin.ext
    change k.val = 0
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

end Components

section Composite

universe u₁ v₁ u₂ v₂ u₃ v₃ w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O₁ : Type u₁} {O₂ : Type u₂} {O₃ : Type u₃}
  {Q₁ : ParityLinearQuiver.{u₁, v₁, w} K O₁} {Q₂ : ParityLinearQuiver.{u₂, v₂, w} K O₂}
  {Q₃ : ParityLinearQuiver.{u₃, v₃, w} K O₃}
  {C₁ : AInfinityCategory Q₁} {C₂ : AInfinityCategory Q₂} {C₃ : AInfinityCategory Q₃}
  (I : C₁.ParityFunctor C₂) (G : C₂.ParityFunctor C₃)

/-- The twisting matrix of a strict functor is the unary map applied entrywise. -/
theorem mapTwisting_of_higherVanish (hI : HigherVanish I.component)
    (T : C₁.OneSidedTwistedComplex) (i j : Fin T.length) :
    mapTwisting I T i j = I.component.first _ _ (T.δ i j) := by
  apply Q₂.inclusion_injective
  rw [← pathSum_mapTwisting I T i j]
  rw [pathSum_of_higherVanish hI T.label _ (includeMatrix_triangular T.triangular) i j]
  simp only [includeMatrix, Q₁.π_ι]

/-- The general termwise comparison: `G` on unary images agrees with `F`. -/
private theorem extend_comp_first (F : C₁.ParityFunctor C₃)
    (hobj : F.obj = G.obj ∘ I.obj)
    (hcomp : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O₁)
      (x : ∀ j : Fin n, Q₁.hom (X j.castSucc) (X j.succ)),
      HEq (F.component n X x)
        (G.component n (I.obj ∘ X) (fun j ↦ I.component.first _ _ (x j))))
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → O₁)
    (x : ∀ j : Fin n, Q₁.hom (X j.castSucc) (X j.succ)) :
    G.component.extend (I.obj ∘ X)
        (fun j ↦ Q₂.ι _ _ (I.component.first (X j.castSucc) (X j.succ) (x j))) =
      F.component.extend X (fun j ↦ Q₁.ι _ _ (x j)) := by
  obtain ⟨fobj, fcomp, fdeg, fchain, fbin, fhigher⟩ := F
  subst hobj
  have h := eq_of_heq (hcomp n hn X x)
  have h1 := FunctorComponents.extend_included G.component (I.obj ∘ X)
    (fun j ↦ I.component.first (X j.castSucc) (X j.succ) (x j))
  have h2 := FunctorComponents.extend_included fcomp X x
  exact h1.trans ((congrArg _ h.symm).trans h2.symm)

variable {I G}

/-- The pushforward of a twisted complex along the composite is the iterated pushforward. -/
theorem map_eq_map_map_of_higherVanish (hI : HigherVanish I.component)
    (F : C₁.ParityFunctor C₃) (hobj : F.obj = G.obj ∘ I.obj)
    (hcomp : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O₁)
      (x : ∀ j : Fin n, Q₁.hom (X j.castSucc) (X j.succ)),
      HEq (F.component n X x)
        (G.component n (I.obj ∘ X) (fun j ↦ I.component.first _ _ (x j))))
    (T : C₁.OneSidedTwistedComplex) :
    map F T = map G (map I T) := by
  have hext := extend_comp_first I G F hobj hcomp
  obtain ⟨fobj, fcomp, fdeg, fchain, fbin, fhigher⟩ := F
  subst hobj
  have hδ : ∀ i j, mapTwisting ⟨G.obj ∘ I.obj, fcomp, fdeg, fchain, fbin, fhigher⟩ T i j =
      mapTwisting G (map I T) i j := by
    intro i j
    apply Q₃.inclusion_injective
    let F' : C₁.ParityFunctor C₃ := ⟨G.obj ∘ I.obj, fcomp, fdeg, fchain, fbin, fhigher⟩
    have e1 := pathSum_mapTwisting F' T i j
    have e2 := pathSum_mapTwisting G (map I T) i j
    refine e1.symm.trans (Eq.trans ?_ e2)
    have hent : ∀ a b : Fin T.length, a < b →
        includeMatrix (map I T).δ a b = Q₂.ι _ _ (I.component.first _ _ (T.δ a b)) := by
      intro a b _
      change Q₂.ι _ _ (mapTwisting I T _ _) = _
      rw [mapTwisting_of_higherVanish I hI]
    unfold pathSum evaluate
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hP := P.arity_pos
    change _ = G.component.extend ((map I T).label ∘ P.vertex)
      (fun e ↦ includeMatrix (map I T).δ (P.vertex e.castSucc) (P.vertex e.succ))
    have hent' : (fun e : Fin P.arity ↦
        includeMatrix (map I T).δ (P.vertex e.castSucc) (P.vertex e.succ)) =
        fun e ↦ Q₂.ι _ _ (I.component.first _ _
          (T.δ (P.vertex e.castSucc) (P.vertex e.succ))) :=
      funext fun e ↦ hent _ _ (P.left_lt_right e)
    rw [hent']
    exact (hext _ hP (T.label ∘ P.vertex)
      (fun e ↦ T.δ (P.vertex e.castSucc) (P.vertex e.succ))).symm
  unfold map
  congr 1
  funext i j
  exact hδ i j

/-- The unary component of the twisted extension of the composite is the composite of the
unary components of the twisted extensions. -/
theorem mapHomLinear_heq_of_higherVanish (hI : HigherVanish I.component)
    (F : C₁.ParityFunctor C₃) (hobj : F.obj = G.obj ∘ I.obj)
    (hcomp : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O₁)
      (x : ∀ j : Fin n, Q₁.hom (X j.castSucc) (X j.succ)),
      HEq (F.component n X x)
        (G.component n (I.obj ∘ X) (fun j ↦ I.component.first _ _ (x j))))
    (T S : C₁.OneSidedTwistedComplex) (f : HomCochains T S) :
    HEq (mapHomLinear F T S f)
      (mapHomLinear G (map I T) (map I S) (mapHomLinear I T S f)) := by
  have hext := extend_comp_first I G F hobj hcomp
  obtain ⟨fobj, fcomp, fdeg, fchain, fbin, fhigher⟩ := F
  subst hobj
  apply heq_of_eq
  funext i j
  apply Q₃.inclusion_injective
  let F' : C₁.ParityFunctor C₃ := ⟨G.obj ∘ I.obj, fcomp, fdeg, fchain, fbin, fhigher⟩
  have e1 := mixedOperation_included F'.component T S f i j
  have e2 := mixedOperation_included G.component (map I T) (map I S)
    (mapHomLinear I T S f) i j
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [← joined_mapTwisting I T S f]
  have hM : ∀ a b, b ≤ a → joinedMatrix T S f a b = 0 := by
    rw [← joinedCochains_inclusion]
    exact includeMatrix_triangular (joinedCochains_triangular T S f)
  have hent : ∀ a b, a < b →
      pathSum (functorOnPath I (joinedLabel T S)) (joinedMatrix T S f) a b =
        Q₂.ι _ _ (I.component.first _ _ (Q₁.π (joinedLabel T S a) (joinedLabel T S b)
          (joinedMatrix T S f a b))) :=
    fun a b _ ↦ pathSum_of_higherVanish hI (joinedLabel T S) _ hM a b
  unfold pathSum evaluate
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hP := P.arity_pos
  let x : ∀ e : Fin P.arity, Q₁.hom ((joinedLabel T S ∘ P.vertex) e.castSucc)
      ((joinedLabel T S ∘ P.vertex) e.succ) := fun e ↦
    Q₁.π _ _ (joinedMatrix T S f (P.vertex e.castSucc) (P.vertex e.succ))
  have hGx : G.component.extend (joinedLabel (map I T) (map I S) ∘ P.vertex)
      (fun e ↦ pathSum (functorOnPath I (joinedLabel T S)) (joinedMatrix T S f)
        (P.vertex e.castSucc) (P.vertex e.succ)) =
      G.component.extend (I.obj ∘ (joinedLabel T S ∘ P.vertex))
        (fun e ↦ Q₂.ι _ _ (I.component.first _ _ (x e))) := by
    congr 1
    · rw [joined_map_label I T S]
      rfl
    · funext e
      exact hent _ _ (P.left_lt_right e)
  have hFx : F'.component.extend (joinedLabel T S ∘ P.vertex) (fun e ↦ Q₁.ι _ _ (x e)) =
      F'.component.extend (joinedLabel T S ∘ P.vertex)
        (fun e ↦ joinedMatrix T S f (P.vertex e.castSucc) (P.vertex e.succ)) := by
    apply congrArg
    funext e
    simp only [x]
    rw [← joinedCochains_inclusion]
    simp only [includeMatrix]
    exact congrArg (Q₁.ι _ _) (Q₁.π_ι _ _ _)
  exact (hFx.symm.trans (hext _ hP _ x).symm).trans hGx.symm

end Composite

end JainFirst.AInfinityCategory.OneSidedTwistedComplex

namespace JainFirst.Unconditional.Marked

open JainFirst.AInfinityCategory JainFirst.AInfinityCategory.OneSidedTwistedComplex
open JainFirst.AInfinityCategory.FunctorComponents

universe u₁ v₁ u₂ v₂ u₃ v₃ w

variable {K : Type w} [CommRing K] [CharP K 2]
  {O₁ : Type u₁} {O₂ : Type u₂} {O₃ : Type u₃}
  {Q₁ : ParityLinearQuiver.{u₁, v₁, w} K O₁} {Q₂ : ParityLinearQuiver.{u₂, v₂, w} K O₂}
  {Q₃ : ParityLinearQuiver.{u₃, v₃, w} K O₃}
  {C₁ : AInfinityCategory Q₁} {C₂ : AInfinityCategory Q₂} {C₃ : AInfinityCategory Q₃}

/-- A functor whose unary component factors (up to the object identification) through two
unit-preserving functors preserves units. -/
theorem unitPreservingHomotopy_of_comp_first (Φ : C₁.ParityFunctor C₃)
    (Ψ₁ : C₁.ParityFunctor C₂) (Ψ₂ : C₂.ParityFunctor C₃)
    (U₁ : C₁.CohomologicalUnits) (U₂ : C₂.CohomologicalUnits) (U₃ : C₃.CohomologicalUnits)
    (hobj : ∀ X, Φ.obj X = Ψ₂.obj (Ψ₁.obj X))
    (hfirst : ∀ X a, HEq (Φ.component.first X X a)
      (Ψ₂.component.first (Ψ₁.obj X) (Ψ₁.obj X) (Ψ₁.component.first X X a)))
    (h₁ : Floer.V4.UnitPreservingHomotopy C₁ C₂ Ψ₁ U₁ U₂)
    (h₂ : Floer.V4.UnitPreservingHomotopy C₂ C₃ Ψ₂ U₂ U₃) :
    Floer.V4.UnitPreservingHomotopy C₁ C₃ Φ U₁ U₃ := by
  intro X
  obtain ⟨b₁, hb₁⟩ := h₁ X
  obtain ⟨b₂, hb₂⟩ := h₂ (Ψ₁.obj X)
  have key : ∃ h : Q₃.hom (Ψ₂.obj (Ψ₁.obj X)) (Ψ₂.obj (Ψ₁.obj X)),
      C₃.m.differential _ _ h =
        Ψ₂.component.first _ _ (Ψ₁.component.first X X (U₁.cycle X).val) -
          (U₃.cycle (Ψ₂.obj (Ψ₁.obj X))).val := by
    refine ⟨Ψ₂.component.first _ _ b₁ + b₂, ?_⟩
    rw [map_add, ← Ψ₂.chain, hb₁, hb₂, map_sub]
    abel
  have transport : ∀ (Y : O₃) (_hY : Y = Ψ₂.obj (Ψ₁.obj X)) (a : Q₃.hom Y Y),
      HEq a (Ψ₂.component.first _ _ (Ψ₁.component.first X X (U₁.cycle X).val)) →
        ∃ h : Q₃.hom Y Y, C₃.m.differential Y Y h = a - (U₃.cycle Y).val := by
    intro Y hY a ha
    subst hY
    rw [eq_of_heq ha]
    exact key
  exact transport _ (hobj X) _ (hfirst X _)

/-- Unit preservation of the twisted extension of a composite with a strict functor. -/
theorem twistedUnitPreserving_of_comp (I : C₁.ParityFunctor C₂) (G : C₂.ParityFunctor C₃)
    (hI : HigherVanish I.component) (F : C₁.ParityFunctor C₃)
    (hobj : F.obj = G.obj ∘ I.obj)
    (hcomp : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O₁)
      (x : ∀ j : Fin n, Q₁.hom (X j.castSucc) (X j.succ)),
      HEq (F.component n X x)
        (G.component n (I.obj ∘ X) (fun j ↦ I.component.first _ _ (x j))))
    (U₁ : (twistedCategory C₁).CohomologicalUnits) (U₂ : (twistedCategory C₂).CohomologicalUnits)
    (U₃ : (twistedCategory C₃).CohomologicalUnits)
    (h₁ : Floer.V4.UnitPreservingHomotopy (twistedCategory C₁) (twistedCategory C₂)
      (twistedFunctor C₁ C₂ I) U₁ U₂)
    (h₂ : Floer.V4.UnitPreservingHomotopy (twistedCategory C₂) (twistedCategory C₃)
      (twistedFunctor C₂ C₃ G) U₂ U₃) :
    Floer.V4.UnitPreservingHomotopy (twistedCategory C₁) (twistedCategory C₃)
      (twistedFunctor C₁ C₃ F) U₁ U₃ := by
  refine unitPreservingHomotopy_of_comp_first (twistedFunctor C₁ C₃ F)
    (twistedFunctor C₁ C₂ I) (twistedFunctor C₂ C₃ G) U₁ U₂ U₃
    (fun T ↦ map_eq_map_map_of_higherVanish hI F hobj hcomp T) (fun T a ↦ ?_) h₁ h₂
  rw [twistedFunctor_first, twistedFunctor_first, twistedFunctor_first]
  exact mapHomLinear_heq_of_higherVanish hI F hobj hcomp T T a

end JainFirst.Unconditional.Marked
