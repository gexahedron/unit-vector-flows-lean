module

public import TauCeti.Algebra.Homology.SquareZero

/-!
# Homology comparisons for finite filtrations of matrix cochains

A bounded coordinate filtration can be described by a natural-number weight for each entry.
If a cochain is zero at lower weights, a filtered map acts at the next weight by its diagonal.
One can then solve a boundary equation one weight at a time. Applying this to the mapping
cone proves a quasi-isomorphism criterion for filtered chain maps.
-/

public noncomputable section

namespace JainFirst

open LinearMap

universe w u v v'

variable {K : Type w} [CommRing K] {I : Type u}
  {M : I → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  {N : I → Type v'} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]

/-- A map acts by its diagonal on the first possibly nonzero weight of an input. -/
def ActsDiagonallyAtFirstWeight (weight : I → ℕ) (f : (∀ i, M i) →ₗ[K] (∀ i, N i))
    (f₀ : ∀ i, M i →ₗ[K] N i) : Prop :=
  ∀ i x, (∀ j, weight j < weight i → x j = 0) → f x i = f₀ i (x i)

private theorem ker_le_range_of_diagonal (weight : I → ℕ) (bound : ℕ)
    (hb : ∀ i, weight i < bound) (d : Module.End K (∀ i, M i))
    (d₀ : ∀ i, Module.End K (M i)) (hd : d ∘ₗ d = 0)
    (htri : ActsDiagonallyAtFirstWeight weight d d₀)
    (hex : ∀ i, ker (d₀ i) ≤ range (d₀ i)) :
    ker d ≤ range d := by
  classical
  intro x hx
  have hsolve (k : ℕ) : ∃ y, ∀ i, weight i < k → (x - d y) i = 0 := by
    induction k with
    | zero => exact ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      let r := x - d y
      have hr : d r = 0 := by
        have hdy : d (d y) = 0 := LinearMap.congr_fun hd y
        rw [map_sub, mem_ker.mp hx, hdy, sub_self]
      have hker (i : I) (hi : weight i = k) : r i ∈ ker (d₀ i) := by
        rw [mem_ker, ← htri i r (fun j hj ↦ hy j (hi ▸ hj)), hr, Pi.zero_apply]
      let z (i : I) : M i :=
        if hi : weight i = k then Classical.choose (hex i (hker i hi)) else 0
      refine ⟨y + z, fun i hi ↦ ?_⟩
      have hz : ∀ j, weight j < weight i → z j = 0 := by
        intro j hj
        exact dite_eq_right (by omega)
      have he (i) : (x - d (y + z)) i = r i - d z i := by
        simp only [r, map_add, Pi.sub_apply, Pi.add_apply, sub_sub]
      rw [he, htri i z hz, sub_eq_zero]
      by_cases h : weight i = k
      · unfold z
        rw [dite_eq_left h]
        exact (Classical.choose_spec (hex i (hker i h))).symm
      · rw [show z i = 0 from dite_eq_right h, map_zero]
        exact hy i (by omega)
  obtain ⟨y, hy⟩ := hsolve bound
  refine ⟨y, ?_⟩
  have he : x - d y = 0 := funext fun i ↦ hy i (hb i)
  exact (sub_eq_zero.mp he).symm

private def splitProduct : (∀ i, M i × N i) ≃ₗ[K] (∀ i, M i) × (∀ i, N i) where
  toFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv x := funext fun i ↦ Prod.eta (x i)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A filtered chain map with a finite coordinate weight bound is a quasi-isomorphism when
each diagonal chain map is a quasi-isomorphism. -/
theorem homologyMap_bijective_of_diagonal (weight : I → ℕ) (bound : ℕ)
    (hb : ∀ i, weight i < bound)
    (d : Module.End K (∀ i, M i)) (e : Module.End K (∀ i, N i))
    (f : (∀ i, M i) →ₗ[K] (∀ i, N i)) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f)
    (d₀ : ∀ i, Module.End K (M i)) (e₀ : ∀ i, Module.End K (N i))
    (f₀ : ∀ i, M i →ₗ[K] N i)
    (hd₀ : ∀ i, d₀ i ∘ₗ d₀ i = 0) (he₀ : ∀ i, e₀ i ∘ₗ e₀ i = 0)
    (hf₀ : ∀ i, f₀ i ∘ₗ d₀ i = e₀ i ∘ₗ f₀ i)
    (td : ActsDiagonallyAtFirstWeight weight d d₀)
    (te : ActsDiagonallyAtFirstWeight weight e e₀)
    (tf : ActsDiagonallyAtFirstWeight weight f f₀)
    (hbij : ∀ i, Function.Bijective (homologyMap (f₀ i) (hd₀ i) (he₀ i) (hf₀ i))) :
    Function.Bijective (homologyMap f hd he hf) := by
  apply (ker_le_range_mappingCone_iff f hd he hf).mp
  let E : (∀ i, M i × N i) ≃ₗ[K] (∀ i, M i) × (∀ i, N i) := splitProduct
  let D := E.symm.toLinearMap ∘ₗ mappingCone d e f ∘ₗ E.toLinearMap
  let D₀ i := mappingCone (d₀ i) (e₀ i) (f₀ i)
  have hD : D ∘ₗ D = 0 := by
    apply LinearMap.ext
    intro x
    change E.symm (mappingCone d e f (E (E.symm (mappingCone d e f (E x))))) = 0
    have hD₂ : mappingCone d e f (mappingCone d e f (E x)) = 0 :=
      LinearMap.congr_fun (mappingCone_comp_self f hd he hf) (E x)
    rw [E.apply_symm_apply, hD₂, map_zero]
  have hdiag : ActsDiagonallyAtFirstWeight weight D D₀ := by
    intro i x hx
    change E.symm (mappingCone d e f (E x)) i = mappingCone (d₀ i) (e₀ i) (f₀ i) (x i)
    rw [mappingCone_apply, mappingCone_apply]
    change (-(d (fun j ↦ (x j).1)) i, f (fun j ↦ (x j).1) i + e (fun j ↦ (x j).2) i) =
      (-(d₀ i (x i).1), f₀ i (x i).1 + e₀ i (x i).2)
    have hM j hj : (x j).1 = 0 := congrArg Prod.fst (hx j hj)
    have hN j hj : (x j).2 = 0 := congrArg Prod.snd (hx j hj)
    rw [td i _ hM, tf i _ hM, te i _ hN]
  have hEx := ker_le_range_of_diagonal weight bound hb D D₀ hD hdiag
    (fun i ↦ (ker_le_range_mappingCone_iff (f₀ i) (hd₀ i) (he₀ i) (hf₀ i)).mpr (hbij i))
  intro x hx
  obtain ⟨y, hy⟩ := hEx (x := E.symm x) (by
    change E.symm (mappingCone d e f (E (E.symm x))) = 0
    rw [LinearEquiv.apply_symm_apply, mem_ker.mp hx, map_zero])
  refine ⟨E y, ?_⟩
  exact E.symm.injective hy

end JainFirst
