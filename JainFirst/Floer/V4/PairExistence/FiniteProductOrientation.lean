module

public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.Orientation.Prod
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A product of finitely many copies of the same oriented manifold is oriented in its actual product model. -/

public noncomputable section

open Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open TauCeti

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

local notation "ProdModel" ι => ModelWithCorners.pi (fun _ : ι ↦ I)

private def finSuccProductDiffeomorph (n : ℕ) :
    (Fin (n + 1) → M) ≃ₘ^1⟮ProdModel (Fin (n + 1)), I.prod (ProdModel (Fin n))⟯ (M × (Fin n → M)) where
  toEquiv :=
    { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
      invFun := fun x ↦ Fin.cons x.1 x.2
      left_inv := fun x ↦ by
        funext i
        cases i using Fin.cases <;> simp
      right_inv := fun x ↦ by
        apply Prod.ext
        · change Fin.cons (α := fun _ : Fin (n + 1) ↦ M) x.1 x.2 0 = x.1
          rw [Fin.cons_zero]
        · funext i
          change Fin.cons (α := fun _ : Fin (n + 1) ↦ M) x.1 x.2 i.succ = x.2 i
          rw [Fin.cons_succ] }
  contMDiff_toFun := contMDiff_apply.prodMk (contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply)
  contMDiff_invFun := by
    apply contMDiff_pi_iff.2
    intro i
    cases i using Fin.cases with
    | zero =>
      simpa only [Equiv.coe_fn_symm_mk, Fin.cons_zero] using
        (contMDiff_fst : ContMDiff (I.prod (ProdModel (Fin n))) I 1 (Prod.fst : M × (Fin n → M) → M))
    | succ i =>
      simpa only [Equiv.coe_fn_symm_mk, Fin.cons_succ, Function.comp_def] using (contMDiff_apply (i := i)).comp
        (contMDiff_snd : ContMDiff (I.prod (ProdModel (Fin n))) (ProdModel (Fin n)) 1
          (Prod.snd : M × (Fin n → M) → Fin n → M))

/-- The actual finite Pi model admits the product orientation, using the natural
order on `Fin n` to put the real factor orientations in order. -/
def finProductManifoldOrientation {d : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin d)) (n : ℕ) :
    TauCeti.Manifold.Orientation (ProdModel (Fin n)) (Fin n → M) (Fin (n * d)) := by
  have hd : finrank ℝ E = d := by simpa using o.card_eq.symm
  induction n with
  | zero =>
    have hn : finrank ℝ (Fin 0 → E) = 0 := by simp [Module.finrank_pi_fintype]
    let e := (Module.finBasisOfFinrankEq ℝ (Fin 0 → E) hn).orientation
    rw [Nat.zero_mul]
    refine TauCeti.Manifold.Orientation.ofVectorBundleOrientation e (by simpa using hn.symm) ?_
    refine ⟨fun _ ↦ e, fun b ↦ Eventually.of_forall fun x _ ↦ ?_⟩
    have hx : x = b := Subsingleton.elim _ _
    subst x
    rfl
  | succ n ih =>
    let D := finSuccProductDiffeomorph (I := I) (M := M) n
    let o₁ := (o.prod ih).reindex (finCongr
      (show d + n * d = (n + 1) * d by rw [Nat.add_mul, one_mul, add_comm]))
    exact o₁.pullback D.contMDiff (fun x ↦ D.isInvertible_mfderiv (x := x) one_ne_zero)
      (by simp [Module.finrank_pi_fintype, hd])

/-- Product orientation on the actual finite indexed product, using the fixed
finite enumeration of its factors. -/
def fintypeProductManifoldOrientation {ι : Type} [Fintype ι] {d : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin d)) :
    TauCeti.Manifold.Orientation (ProdModel ι) (ι → M) (Fin (Fintype.card ι * d)) := by
  let e := Fintype.equivFin ι
  let D : (ι → M) ≃ₘ^1⟮ProdModel ι, ProdModel (Fin (Fintype.card ι))⟯ (Fin (Fintype.card ι) → M) :=
    { toEquiv :=
        { toFun := fun x i ↦ x (e.symm i)
          invFun := fun x i ↦ x (e i)
          left_inv := by intro x; funext i; exact congrArg x (e.symm_apply_apply i)
          right_inv := by intro x; funext i; exact congrArg x (e.apply_symm_apply i) }
      contMDiff_toFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply
      contMDiff_invFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply }
  have hd : finrank ℝ E = d := by simpa using o.card_eq.symm
  exact (finProductManifoldOrientation o (Fintype.card ι)).pullback D.contMDiff
    (fun x ↦ D.isInvertible_mfderiv (x := x) one_ne_zero) (by simp [Module.finrank_pi_fintype, hd])

end JainFirst.Floer.V4

