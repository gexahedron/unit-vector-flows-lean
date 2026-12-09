module

public import TauCeti.Analysis.Calculus.ContDiff.LinearIsometry

/-!
# Smoothness with values in closed coordinate spaces

On an open domain, smoothness into a closed submodule can be checked in the ambient
Banach space. Taylor coefficients remain in the closed submodule and lift through
its isometric inclusion. This applies to the closed compatible section coordinates
without requiring a complemented subspace or a smooth bump function on that space.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.UREG

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem taylor_mem_closed {n : WithTop ℕ∞} {s : Set D} (hs : IsOpen s)
    {f : D → F} {q : D → FormalMultilinearSeries ℝ D F}
    (hq : HasFTaylorSeriesUpToOn n f q s) {S : Submodule ℝ F}
    (hS : IsClosed (S : Set F)) (hf : ∀ x ∈ s, f x ∈ S)
    (m : ℕ) (hm : m ≤ n) (x : D) (hx : x ∈ s) (v : Fin m → D) :
    q x m v ∈ S := by
  let R (m : ℕ) : Submodule ℝ (D [×m]→L[ℝ] F) :=
    { carrier := {a | ∀ w, a w ∈ S}
      zero_mem' := fun _ ↦ S.zero_mem
      add_mem' := fun ha hb w ↦ S.add_mem (ha w) (hb w)
      smul_mem' := fun c _ ha w ↦ S.smul_mem c (ha w) }
  have hR (m : ℕ) : IsClosed (R m : Set (D [×m]→L[ℝ] F)) := by
    change IsClosed {a : D [×m]→L[ℝ] F | ∀ w, a w ∈ S}
    simp only [ofPred_forall]
    exact isClosed_iInter fun w ↦ hS.preimage (continuous_eval_const w)
  induction m generalizing x with
  | zero =>
    rw [hq.zero_eq' hx]
    exact hf x hx
  | succ m ih =>
    have hlt : (m : WithTop ℕ∞) < (m + 1 : ℕ) := by
      exact_mod_cast Nat.lt_succ_self m
    have hmn : (m : WithTop ℕ∞) < n := lt_of_lt_of_le hlt hm
    have hd := (hq.fderivWithin m hmn x hx).hasFDerivAt (hs.mem_nhds hx)
    have hv := hd.apply_mem_of_eventually_sub_mem (hR m)
      (eventually_of_mem (hs.mem_nhds hx) fun y hy ↦
        (R m).sub_mem (ih (le_of_lt hmn) y hy) (ih (le_of_lt hmn) x hx)) (v 0)
    simpa only [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      using hv (Fin.tail v)

private theorem lift_taylor_on {n : WithTop ℕ∞} {s : Set D} (hs : IsOpen s)
    (i : E →ₗᵢ[ℝ] F) {f : D → E} {q : D → FormalMultilinearSeries ℝ D F}
    (hq : HasFTaylorSeriesUpToOn n (i ∘ f) q s)
    (hQ : ∀ m : ℕ, m ≤ n → ∀ x ∈ s, ∀ v, q x m v ∈ i.toLinearMap.range) :
    ∃ p : D → FormalMultilinearSeries ℝ D E, HasFTaylorSeriesUpToOn n f p s := by
  classical
  let J (m : ℕ) : (D [×m]→L[ℝ] E) →ₗᵢ[ℝ] (D [×m]→L[ℝ] F) :=
    { toLinearMap := (ContinuousLinearMap.compContinuousMultilinearMapL
        ℝ (fun _ : Fin m ↦ D) E F i.toContinuousLinearMap).toLinearMap
      norm_map' := i.norm_compContinuousMultilinearMap }
  let p : D → FormalMultilinearSeries ℝ D E := fun x m ↦
    if h : (m : WithTop ℕ∞) ≤ n ∧ x ∈ s then
      i.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
        ((q x m).codRestrict i.toLinearMap.range (hQ m h.1 x h.2))
    else 0
  have hJp (m : ℕ) (hm : (m : WithTop ℕ∞) ≤ n) (x : D) (hx : x ∈ s) :
      J m (p x m) = q x m := by
    ext v
    change i (p x m v) = q x m v
    simp only [p, dite_eq_left (And.intro hm hx),
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
    exact congrArg Subtype.val (i.equivRange.apply_symm_apply ⟨q x m v, hQ m hm x hx v⟩)
  refine ⟨p, ?_⟩
  constructor
  · intro x hx
    apply i.injective
    rw [ContinuousMultilinearMap.curry0_apply]
    change J 0 (p x 0) 0 = i (f x)
    rw [hJp 0 (by simp) x hx]
    exact hq.zero_eq x hx
  · intro m hm x hx
    have hm' : (m : WithTop ℕ∞) ≤ n := le_of_lt hm
    have hsucc : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ n :=
      ENat.add_one_natCast_le_withTop_of_lt hm
    have hc : ContinuousOn (fun y ↦ p y m) s :=
      (J m).isometry.isEmbedding.continuousOn_iff.2
        ((hq.cont m hm').congr fun y hy ↦ hJp m hm' y hy)
    have hd : (J m).toContinuousLinearMap.comp (p x (m + 1)).curryLeft =
        (q x (m + 1)).curryLeft := by
      ext v w
      exact congrArg (fun a : D [×(m + 1)]→L[ℝ] F ↦ a (Fin.cons v w))
        (hJp (m + 1) hsucc x hx)
    apply HasFDerivAt.hasFDerivWithinAt
    exact HasFDerivAt.of_comp_of_isEmbedding (hc.continuousAt (hs.mem_nhds hx))
      (J m).toContinuousLinearMap.hasFDerivAt (J m).isEmbedding
      (by simpa only [hd] using
        (hq.fderivWithin m hm x hx).hasFDerivAt (hs.mem_nhds hx))
      (eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ hJp m hm' y hy)
  · intro m hm
    exact (J m).isometry.isEmbedding.continuousOn_iff.2
      ((hq.cont m hm).congr fun x hx ↦ hJp m hm x hx)

/-- A closed isometric inclusion reflects finite-order and smooth regularity on an
open domain. In particular this applies to closed Banach coordinate subspaces. -/
theorem contDiffOn_closedIsometry_iff (i : E →ₗᵢ[ℝ] F)
    (hi : IsClosed (range i)) {n : ℕ∞} {s : Set D} (hs : IsOpen s) {f : D → E} :
    ContDiffOn ℝ n (i ∘ f) s ↔ ContDiffOn ℝ n f s := by
  constructor
  · intro h
    have hq := h.ftaylorSeriesWithin hs.uniqueDiffOn
    obtain ⟨p, hp⟩ := lift_taylor_on hs i hq fun m hm x hx v ↦
      taylor_mem_closed hs hq (S := i.toLinearMap.range) hi
        (fun y _ ↦ ⟨f y, rfl⟩) m hm x hx v
    exact hp.contDiffOn
  · intro h
    exact i.contDiff.comp_contDiffOn h

/-- Smoothness into a closed submodule is equivalent to ambient smoothness on an
open domain; the submodule need not have a continuous linear projection. -/
theorem contDiffOn_closedSubmodule_iff (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    {n : ℕ∞} {s : Set D} (hs : IsOpen s) {f : D → S} :
    ContDiffOn ℝ n (fun x ↦ (f x).val) s ↔ ContDiffOn ℝ n f s := by
  apply contDiffOn_closedIsometry_iff S.subtypeₗᵢ _ hs
  convert hS using 1
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

end JainFirst.UREG
