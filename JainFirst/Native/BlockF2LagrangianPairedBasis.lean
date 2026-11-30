module

public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Paired bases of a compatible almost complex structure

A Lagrangian plane and its image under the compatible structure span the
ambient space with the same real basis on both factors.
-/

public noncomputable section

open Function Module Set TauCeti

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A Lagrangian plane in a compatible pair admits a real basis whose (J)-images
supply the second half of a basis of the ambient fibre. -/
theorem exists_lagrangian_paired_basis
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {form : SymplecticForm V} {J : AlmostComplexStructure V}
    {L : Submodule ℝ V} (hc : form.Compatible J) (hL : form.IsLagrangian L) :
    let n := finrank ℝ L
    ∃ b : Basis (Sum (Fin n) (Fin n)) ℝ V,
      Submodule.span ℝ (range fun i ↦ b (Sum.inl i)) = L ∧
      ∀ i, J (b (Sum.inl i)) = b (Sum.inr i) := by
  let f : L × L →ₗ[ℝ] V := L.subtype.coprod (J.toLinearMap.comp L.subtype)
  have hinj : Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm ?_ bot_le
    intro x hx
    change (x.1 : V) + J (x.2 : V) = 0 at hx
    have hJx : J (x.2 : V) = -(x.1 : V) := by
      rwa [eq_neg_iff_add_eq_zero, add_comm]
    have hJmem : J (x.2 : V) ∈ L := hJx ▸ L.neg_mem x.1.property
    have hzero : form.associatedBilinForm J (x.2 : V) (x.2 : V) = 0 := by
      rw [SymplecticForm.associatedBilinForm_apply]
      exact (SymplecticForm.isIsotropic_iff.mp hL.isIsotropic) _ x.2.property _ hJmem
    have hb : x.2 = 0 := Subtype.ext (hc.associatedBilinForm_self_eq_zero.mp hzero)
    have ha : x.1 = 0 := Subtype.ext (by simpa [hb] using hx)
    rw [Submodule.mem_bot]
    exact Prod.ext ha hb
  have hdim : finrank ℝ (L × L) = finrank ℝ V := by
    rw [finrank_prod, ← two_mul]
    exact hL.two_mul_finrank
  let E := f.linearEquivOfInjective hinj hdim
  let b₀ := Module.finBasis ℝ L
  let b := (b₀.prod b₀).map E
  have hleft (i : Fin (finrank ℝ L)) : b (Sum.inl i) = (b₀ i : V) := by
    change f (b₀.prod b₀ (Sum.inl i)) = _
    simp only [f, LinearMap.coprod_apply, Submodule.subtype_apply,
      Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, map_zero, add_zero]
  have hright (i : Fin (finrank ℝ L)) : b (Sum.inr i) = J (b₀ i : V) := by
    change f (b₀.prod b₀ (Sum.inr i)) = _
    simp only [f, LinearMap.coprod_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd, Submodule.coe_zero, zero_add]
  refine ⟨b, ?_, fun i ↦ by rw [hleft, hright]⟩
  have he : (fun i ↦ b (Sum.inl i)) = L.subtype ∘ b₀ := funext hleft
  rw [he, range_comp, ← Submodule.map_span, b₀.span_eq, Submodule.map_top, Submodule.range_subtype]

set_option maxHeartbeats 3200000 in
/-- Two compatible Lagrangian plane models in the same finite-dimensional normed
fibre are identified by a bounded equivalence intertwining their complex structures. -/
theorem exists_lagrangian_fibreEquiv_intertwining
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {form form' : SymplecticForm V} {J J' : AlmostComplexStructure V}
    {L L' : Submodule ℝ V} (hc : form.Compatible J) (hc' : form'.Compatible J')
    (hL : form.IsLagrangian L) (hL' : form'.IsLagrangian L') :
    ∃ A : V ≃L[ℝ] V, L.map A.toLinearMap = L' ∧ ∀ v, J' (A v) = A (J v) := by
  obtain ⟨b, hb, hbJ⟩ := exists_lagrangian_paired_basis hc hL
  obtain ⟨b', hb', hbJ'⟩ := exists_lagrangian_paired_basis hc' hL'
  have hn : finrank ℝ L = finrank ℝ L' := by
    have h := hL.two_mul_finrank.trans hL'.two_mul_finrank.symm
    omega
  let k := finCongr hn
  let A := (b.equiv b' (Equiv.sumCongr k k)).toContinuousLinearEquiv
  have hleft (i : Fin (finrank ℝ L)) : A (b (Sum.inl i)) = b' (Sum.inl (k i)) := by
    change (b.equiv b' (Equiv.sumCongr k k)) (b (Sum.inl i)) = _
    exact Basis.equiv_apply b (Sum.inl i) b' (Equiv.sumCongr k k)
  have hright (i : Fin (finrank ℝ L)) : A (b (Sum.inr i)) = b' (Sum.inr (k i)) := by
    change (b.equiv b' (Equiv.sumCongr k k)) (b (Sum.inr i)) = _
    exact Basis.equiv_apply b (Sum.inr i) b' (Equiv.sumCongr k k)
  refine ⟨A, ?_, ?_⟩
  · rw [← hb, ← hb', Submodule.map_span]
    apply congrArg (Submodule.span ℝ)
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨k i, (hleft i).symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨b (Sum.inl (k.symm i)), ⟨k.symm i, rfl⟩, ?_⟩
      change A (b (Sum.inl (k.symm i))) = b' (Sum.inl i)
      rw [hleft, k.apply_symm_apply]
  · have hComm : J'.toLinearMap.comp A.toLinearMap = A.toLinearMap.comp J.toLinearMap := by
      apply b.ext
      intro a
      change J' (A (b a)) = A (J (b a))
      cases a with
      | inl i => rw [hleft, hbJ' (k i), hbJ i, hright]
      | inr i =>
        have hs : J (b (Sum.inr i)) = -b (Sum.inl i) := by
          rw [← hbJ i, AlmostComplexStructure.apply_apply]
        have ht : J' (b' (Sum.inr (k i))) = -b' (Sum.inl (k i)) := by
          rw [← hbJ' (k i), AlmostComplexStructure.apply_apply]
        rw [hright, ht, hs, map_neg, hleft]
    intro v
    exact DFunLike.congr_fun hComm v

end JainFirst.Native.Slice.Block
