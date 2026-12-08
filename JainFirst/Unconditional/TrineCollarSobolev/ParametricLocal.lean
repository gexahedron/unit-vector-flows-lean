module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTubeValueSmooth

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.TrineCollarSobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {P A E B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A continuous displacement in a smooth parameter-dependent fibre map is
smooth within the source set when its physical value is smooth and the
vertical derivative at the point has a continuous left inverse. -/
theorem contDiffWithinAt_original_fibre_of_local_formula {H : A × E → B}
    {a : P → A} {x : P → E} {y : P → B} {K : Set P} {p : P}
    (hH : ContDiffAt ℝ ∞ H (a p, x p)) (hp : p ∈ K) (ha : ContDiffWithinAt ℝ ∞ a K p) (hx : ContinuousWithinAt x K p)
    (hy : ContDiffWithinAt ℝ ∞ y K p) (heq : EqOn y (fun q ↦ H (a q, x q)) K)
    (R : B →L[ℝ] E) (hR : ∀ v, R (fderiv ℝ H (a p, x p) (0, v)) = v) :
    ContDiffWithinAt ℝ ∞ x K p := by
  let q := (a p, x p)
  let L : A →L[ℝ] E :=
    R.comp ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ A E))
  let F : A × E → A × E := fun z ↦ (z.1, R (H z))
  let e : (A × E) ≃L[ℝ] (A × E) :=
    { toLinearEquiv :=
        { toFun := fun z ↦ (z.1, L z.1 + z.2)
          invFun := fun z ↦ (z.1, z.2 - L z.1)
          left_inv := fun ⟨v, w⟩ ↦ by simp
          right_inv := fun ⟨v, w⟩ ↦ by simp
          map_add' := fun v w ↦ by ext <;> simp [add_assoc, add_left_comm, add_comm]
          map_smul' := fun c v ↦ by ext <;> simp [smul_add] }
      continuous_toFun := continuous_fst.prodMk ((L.continuous.comp continuous_fst).add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (L.continuous.comp continuous_fst)) }
  have he : e.toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ A E).prod (R.comp (fderiv ℝ H q)) := by
    apply ContinuousLinearMap.ext
    intro z
    rcases z with ⟨v, w⟩
    refine Prod.ext rfl ?_
    change L v + w = R (fderiv ℝ H q (v, w))
    have hsplit : (v, w) = ((v, (0 : E)) : A × E) + (0, w) := by simp
    rw [hsplit, map_add, map_add]
    exact congrArg (L v + ·) (hR w).symm
  have hF : ContDiffAt ℝ ∞ F q :=
    contDiffAt_fst.prodMk (R.contDiff.contDiffAt.comp q hH)
  have hD : DifferentiableAt ℝ H q := hH.differentiableAt (by simp)
  have hd : HasFDerivAt F e.toContinuousLinearMap q := by
    rw [he]
    exact (ContinuousLinearMap.fst ℝ A E).hasFDerivAt.prodMk
      (R.hasFDerivAt.comp q hD.hasFDerivAt)
  let i := hF.toOpenPartialHomeomorph F hd (by simp)
  have hi : ContDiffAt ℝ ∞ i.symm (F q) := hF.to_localInverse hd (by simp)
  have hs : q ∈ i.source := hF.mem_toOpenPartialHomeomorph_source hd (by simp)
  let g : P → A × E := fun w ↦ (a w, R (y w))
  have hg : ContDiffWithinAt ℝ ∞ g K p :=
    ha.prodMk (R.contDiff.contDiffAt.comp_contDiffWithinAt p hy)
  have hg₀ : g p = F q := congrArg (fun z ↦ (a p, R z)) (heq hp)
  have hc := (hi.comp_contDiffWithinAt_of_eq p hg hg₀).snd
  apply hc.congr_of_eventuallyEq_of_mem _ hp
  have hnear : ∀ᶠ w in 𝓝[K] p, (a w, x w) ∈ i.source :=
    (ha.continuousWithinAt.prodMk hx).eventually (i.open_source.mem_nhds hs)
  filter_upwards [hnear, self_mem_nhdsWithin] with w hw hK
  have hg' : g w = i (a w, x w) := congrArg (fun z ↦ (a w, R z)) (heq hK)
  exact (congrArg Prod.snd (hg' ▸ i.left_inv hw : i.symm (g w) = (a w, x w))).symm

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.contDiffWithinAt_original_fibre_of_local_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.contDiffWithinAt_original_fibre_of_local_formula
