module

public import JainFirst.Floer.SplitProductCounts
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Paired generator parity on the entire cochain module

The canonical free-module tensor equivalence identifies the sum parity of paired
generators with the internal total-degree tensor grading. The equivalence restricts
to every parity piece, not just to individual basis vectors.
-/

@[expose] public noncomputable section

open TauCeti
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.SplitProduct

variable {K G H : Type*} [CommRing K]

/-- Renaming generators transports exactly their assigned parity supports. -/
theorem rename_freeGrading_mem_iff {Q : Type*} (e : Q ≃ G × H)
    (g : G → ZMod 2) (h : H → ZMod 2) (p : ZMod 2) (x : Q →₀ K) :
    Finsupp.domLCongr (R := K) e x ∈
        (FloerCountData.freeGrading K (fun q : G × H ↦ g q.1 + h q.2)).piece p ↔
      x ∈ (FloerCountData.freeGrading K (fun q ↦ g (e q).1 + h (e q).2)).piece p := by
  classical
  change Finsupp.domLCongr (R := K) e x ∈ Finsupp.supported K K {q | g q.1 + h q.2 = p} ↔
    x ∈ Finsupp.supported K K {q | g (e q).1 + h (e q).2 = p}
  rw [Finsupp.mem_supported, Finsupp.mem_supported]
  have hdom (q : G × H) : Finsupp.domLCongr (R := K) e x q = x (e.symm q) := by
    simp [Finsupp.domLCongr_apply, Finsupp.domCongr, Finsupp.equivMapDomain_apply]
  constructor
  · intro hx q hq
    apply hx
    apply Finsupp.mem_support_iff.mpr
    rw [hdom, Equiv.symm_apply_apply]
    exact Finsupp.mem_support_iff.mp hq
  · intro hx q hq
    have he : e.symm q ∈ x.support := by
      apply Finsupp.mem_support_iff.mpr
      have hq' := Finsupp.mem_support_iff.mp hq
      rw [hdom] at hq'
      exact hq'
    have hc := hx he
    change g (e (e.symm q)).1 + h (e (e.symm q)).2 = p at hc
    change g q.1 + h q.2 = p
    simpa only [Equiv.apply_symm_apply] using hc

/-- The free-module tensor equivalence respects paired parity in both directions. -/
theorem tensorFinsupp_parity_iff (g : G → ZMod 2) (h : H → ZMod 2) (p : ZMod 2)
    (z : (G →₀ K) ⊗[K] (H →₀ K)) :
    finsuppTensorFinsupp' K G H z ∈
        (FloerCountData.freeGrading K (fun x : G × H ↦ g x.1 + h x.2)).piece p ↔
      z ∈ ((FloerCountData.freeGrading K g).tensorProduct
        (FloerCountData.freeGrading K h)).piece p := by
  classical
  let a := FloerCountData.freeGrading K g
  let b := FloerCountData.freeGrading K h
  let c := FloerCountData.freeGrading K (fun x : G × H ↦ g x.1 + h x.2)
  let e := finsuppTensorFinsupp' K G H
  have hforward : (a.tensorProduct b).piece p ≤ (c.piece p).comap e.toLinearMap := by
    apply a.tensorProduct_piece_le_of_add_eq b
    intro r s hrs x hx y hy
    change e (x ⊗ₜ[K] y) ∈ Finsupp.supported K K {q | g q.1 + h q.2 = p}
    change x ∈ Finsupp.supported K K {q | g q = r} at hx
    change y ∈ Finsupp.supported K K {q | h q = s} at hy
    rw [Finsupp.mem_supported]
    intro q hq
    have hp : x q.1 * y q.2 ≠ 0 := by
      have hp' := Finsupp.mem_support_iff.mp hq
      change finsuppTensorFinsupp' K G H (x ⊗ₜ[K] y) (q.1, q.2) ≠ 0 at hp'
      rw [finsuppTensorFinsupp'_apply_apply] at hp'
      exact hp'
    have hxq : x q.1 ≠ 0 := fun hx0 ↦ hp (by rw [hx0, zero_mul])
    have hyq : y q.2 ≠ 0 := fun hy0 ↦ hp (by rw [hy0, mul_zero])
    have hr := (Finsupp.mem_supported K x).mp hx (Finsupp.mem_support_iff.mpr hxq)
    have hs := (Finsupp.mem_supported K y).mp hy (Finsupp.mem_support_iff.mpr hyq)
    change g q.1 + h q.2 = p
    exact (congrArg₂ (· + ·) hr hs).trans hrs
  have hbackward : c.piece p ≤ ((a.tensorProduct b).piece p).comap e.symm.toLinearMap := by
    change Finsupp.supported K K {q : G × H | g q.1 + h q.2 = p} ≤ _
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    change g q.1 + h q.2 = p at hq
    change e.symm (Finsupp.single q 1) ∈ (a.tensorProduct b).piece p
    have he : e.symm (Finsupp.single q 1) =
        Finsupp.single q.1 1 ⊗ₜ[K] Finsupp.single q.2 1 := by
      apply e.injective
      simp [e]
    rw [he]
    have hx : Finsupp.single q.1 (1 : K) ∈ a.piece (g q.1) := by
      change Finsupp.single q.1 1 ∈ Finsupp.supported K K {v | g v = g q.1}
      exact Finsupp.single_mem_supported K (1 : K) (by rfl)
    have hy : Finsupp.single q.2 (1 : K) ∈ b.piece (h q.2) := by
      change Finsupp.single q.2 1 ∈ Finsupp.supported K K {v | h v = h q.2}
      exact Finsupp.single_mem_supported K (1 : K) (by rfl)
    simpa only [hq] using a.tmul_mem_tensorProduct b hx hy
  constructor
  · intro hz
    have ht := hbackward hz
    simpa only [Submodule.mem_comap, LinearEquiv.coe_coe, e, LinearEquiv.symm_apply_apply]
      using ht
  · intro hz
    exact hforward hz

/-- The canonical paired-generator equivalence restricted to one parity piece. -/
def parityTensorEquiv (g : G → ZMod 2) (h : H → ZMod 2) (p : ZMod 2) :
    (FloerCountData.freeGrading K (fun x : G × H ↦ g x.1 + h x.2)).piece p ≃ₗ[K]
      ((FloerCountData.freeGrading K g).tensorProduct
        (FloerCountData.freeGrading K h)).piece p where
  toFun x := ⟨(finsuppTensorFinsupp' K G H).symm x.val,
    (tensorFinsupp_parity_iff g h p _).mp (by simp)⟩
  invFun z := ⟨finsuppTensorFinsupp' K G H z.val,
    (tensorFinsupp_parity_iff g h p _).mpr z.property⟩
  left_inv x := Subtype.ext ((finsuppTensorFinsupp' K G H).apply_symm_apply x.val)
  right_inv z := Subtype.ext ((finsuppTensorFinsupp' K G H).symm_apply_apply z.val)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' r x := Subtype.ext (map_smul _ _ _)

end JainFirst.Floer.SplitProduct
