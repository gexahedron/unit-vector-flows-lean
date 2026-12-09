module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import JainFirst.Floer.SpatialJetOperations
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-! Compact-uniform convergence of chart Hamiltonians implies convergence of their native
Hamiltonian vector fields, also up to a source boundary. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless]

local notation "P" => ℝ × ℝ
local notation "Z" => P × E

/-- Read a scalar Hamiltonian in the chosen target chart, keeping the source coordinates. -/
@[expose] def equationHamiltonianInChartAt (I : ModelWithCorners ℝ E H) (α : M)
    (K : P → M → ℝ) (q : Z) : ℝ :=
  K q.1 ((extChartAt I α).symm q.2)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Joint smoothness of a native Hamiltonian gives smoothness of its scalar chart function. -/
theorem contDiffOn_equationHamiltonianInChartAt_of_contMDiffOn (α : M)
    {D : Set P} {K : P → M → ℝ}
    (hK : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Function.uncurry K) (D ×ˢ (univ : Set M))) :
    ContDiffOn ℝ ∞ (equationHamiltonianInChartAt I α K) (D ×ˢ (extChartAt I α).target) := by
  let S := D ×ˢ (extChartAt I α).target
  have hInv : ContMDiffOn 𝓘(ℝ, Z) I ∞
      (fun p : Z ↦ (extChartAt I α).symm p.2) S :=
    (contMDiffOn_extChartAt_symm α).comp contDiff_snd.contMDiff.contMDiffOn (fun _ hp ↦ hp.2)
  have hRead : ContMDiffOn 𝓘(ℝ, Z) (𝓘(ℝ, P).prod I) ∞
      (fun p : Z ↦ (p.1, (extChartAt I α).symm p.2)) S :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hInv
  exact (hK.comp hRead (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)).contDiffOn

private def equationChartFlat (σ : SmoothTwoForm I M) (α : M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousAlternatingMap.flatL ℝ E ℝ (RoughForm.inChartAt (σ : RoughForm I M ℝ 2) α y)

private def equationChartSharp (σ : SmoothTwoForm I M) (α : M) (y : E) :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  (equationChartFlat σ α y).inverse

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
private theorem equationChartFlat_apply (σ : SmoothTwoForm I M) {α : M} {y : E}
    (hy : y ∈ (extChartAt I α).target) (v w : E) :
    let x := (extChartAt I α).symm y
    let T := trivializationAt E (TangentSpace I) α
    equationChartFlat σ α y v w = σ.flat x (T.symmL ℝ x v) (T.symmL ℝ x w) := by
  have hx : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  have h := TangentBundle.symmL_trivializationAt (I := I) (𝕜 := ℝ) hx
  rw [(extChartAt I α).right_inv hy] at h
  dsimp only
  rw [equationChartFlat, ContinuousAlternatingMap.flatL_apply_apply, RoughForm.inChartAt_apply,
    SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply, ← h]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] in
private theorem equationChartFlat_isInvertible (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)
    {α : M} {y : E} (hy : y ∈ (extChartAt I α).target) :
    (equationChartFlat σ α y).IsInvertible := by
  let x := (extChartAt I α).symm y
  let T := trivializationAt E (TangentSpace I) α
  have : Trivialization.IsLinear ℝ T :=
    inferInstanceAs (Trivialization.IsLinear ℝ (trivializationAt E (TangentSpace I) α))
  have hx : x ∈ T.baseSet := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  apply ContinuousLinearMap.isInvertible_of_separatingLeft
  intro v hv
  have hzero : T.symmL ℝ x v = 0 := (hσ.isInvertible_flat x).injective (by
    apply ContinuousLinearMap.ext
    intro w
    have h := hv (T.continuousLinearMapAt ℝ x w)
    change equationChartFlat σ α y v (T.continuousLinearMapAt ℝ x w) = 0 at h
    rw [equationChartFlat_apply σ hy] at h
    change σ.flat x (T.symmL ℝ x v) (T.symmL ℝ x (T.continuousLinearMapAt ℝ x w)) = 0 at h
    rw [Trivialization.symmL_continuousLinearMapAt T hx] at h
    simpa only [map_zero, zero_apply] using h)
  have hv' : T.continuousLinearMapAt ℝ x (T.symmL ℝ x v) = v :=
    Trivialization.continuousLinearMapAt_symmL T hx v
  exact hv'.symm.trans (by rw [hzero, map_zero])

private theorem contDiffOn_equationChartSharp (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate)
    (α : M) : ContDiffOn ℝ ∞ (equationChartSharp σ α) (extChartAt I α).target := by
  have hs : IsOpen (extChartAt I α).target := isOpen_extChartAt_target α
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hForm : ContDiffOn ℝ ∞ (RoughForm.inChartAt (σ : RoughForm I M ℝ 2) α)
      (extChartAt I α).target := by
    simpa only [hs.interior_eq] using σ.isSmoothForm.contDiffOn_inChartAt_interior_target α
  have hFlat : ContDiffOn ℝ ∞ (equationChartFlat σ α) (extChartAt I α).target := by
    let L : (E [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      (ContinuousAlternatingMap.flatL ℝ E ℝ).toLinearMap
    have hL (f : E [⋀^Fin 2]→L[ℝ] ℝ) : ‖L f‖ ≤ 1 * ‖f‖ := by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      change ‖ContinuousAlternatingMap.flatL ℝ E ℝ f v w‖ ≤ (‖f‖ * ‖v‖) * ‖w‖
      rw [ContinuousAlternatingMap.flatL_apply_apply]
      simpa [Fin.prod_univ_two, mul_assoc] using f.le_opNorm ![v, w]
    have hC : IsBoundedLinearMap ℝ (fun f : E [⋀^Fin 2]→L[ℝ] ℝ ↦ L f) :=
      ⟨⟨map_add L, map_smul L⟩, ⟨1, zero_lt_one, hL⟩⟩
    have hSmooth : ContDiff ℝ ∞ (fun f : E [⋀^Fin 2]→L[ℝ] ℝ ↦ L f) := hC.contDiff
    exact hSmooth.comp_contDiffOn hForm
  intro y hy
  exact (equationChartFlat_isInvertible σ hσ hy).contDiffAt_map_inverse.comp_contDiffWithinAt y
    (hFlat y hy)

private def equationChartFieldEval (p : ((E →L[ℝ] ℝ) →L[ℝ] E) × (Z →L[ℝ] ℝ)) : E :=
  p.1 (p.2.comp (ContinuousLinearMap.inr ℝ P E))

omit [FiniteDimensional ℝ E] in
private theorem contDiff_equationChartFieldEval : ContDiff ℝ ∞ (@equationChartFieldEval E _ _) := by
  let R : (Z →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E Z ℝ).flip (ContinuousLinearMap.inr ℝ P E)
  exact contDiff_fst.clm_apply (R.contDiff.comp contDiff_snd)

/-- A source boundary only affects the joint derivative. Its target-variable restriction is the
ordinary target derivative, since each target chart is open. -/
private theorem hamiltonianVectorFieldInChartAt_eq_within (σ : SmoothTwoForm I M)
    (hσ : σ.IsNondegenerate) (α : M) {D : Set P} {K : P → M → ℝ}
    (hK : ContDiffOn ℝ ∞ (equationHamiltonianInChartAt I α K) (D ×ˢ (extChartAt I α).target)) :
    EqOn (σ.hamiltonianVectorFieldInChartAt α K)
      (fun p ↦ equationChartFieldEval (equationChartSharp σ α p.2,
        fderivWithin ℝ (equationHamiltonianInChartAt I α K) (D ×ˢ (extChartAt I α).target) p))
      (D ×ˢ (extChartAt I α).target) := by
  rintro ⟨z, y⟩ ⟨hz, hy⟩
  let e := extChartAt I α
  let x := e.symm y
  let T := trivializationAt E (TangentSpace I) α
  have : Trivialization.IsLinear ℝ T :=
    inferInstanceAs (Trivialization.IsLinear ℝ (trivializationAt E (TangentSpace I) α))
  have hx : x ∈ e.source := e.map_target hy
  have hx' : x ∈ (chartAt H α).source := by simpa only [← extChartAt_source I] using hx
  have hBase : x ∈ T.baseSet := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  let d := fderivWithin ℝ (equationHamiltonianInChartAt I α K) (D ×ˢ e.target) (z, y)
  let j := ContinuousLinearMap.inr ℝ P E
  have hj : HasFDerivWithinAt (fun t : E ↦ (z, t)) j e.target y := by
    convert (j.hasFDerivAt.const_add (z, (0 : E))).hasFDerivWithinAt using 1
    funext t
    simp [j]
  have hd : HasFDerivAt (K z ∘ e.symm) (d.comp j) y := by
    have hf := ((hK (z, y) ⟨hz, hy⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    exact (hf.comp y hj (fun _ ht ↦ ⟨hz, ht⟩)).hasFDerivAt
      ((isOpen_extChartAt_target α).mem_nhds hy)
  change σ.hamiltonianVectorFieldInChartAt α K (z, y) = (equationChartFlat σ α y).inverse (d.comp j)
  symm
  apply (equationChartFlat_isInvertible σ hσ hy).inverse_apply_eq.mpr
  apply ContinuousLinearMap.ext
  intro w
  rw [equationChartFlat_apply σ hy, SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
  change (d.comp j) w = σ.flat x
    (T.symmL ℝ x (T.continuousLinearMapAt ℝ x (σ.hamiltonianVectorField (K z) x)))
    (T.symmL ℝ x w)
  rw [Trivialization.symmL_continuousLinearMapAt T hBase, hσ.flat_hamiltonianVectorField,
    mvfderiv_apply_eq_mfderiv_apply]
  have hxy : e x = y := e.right_inv hy
  have hdAt : DifferentiableAt ℝ (K z ∘ e.symm) (e x) := hxy.symm ▸ hd.differentiableAt
  have hm := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt (I := I) hx hdAt
  have hm' := DFunLike.congr_fun hm (T.symmL ℝ x w)
  have hT : T.continuousLinearMapAt ℝ x = mfderiv I 𝓘(ℝ, E) e x :=
    TangentBundle.continuousLinearMapAt_trivializationAt hx'
  have hw : (show E from mfderiv I 𝓘(ℝ, E) e x (T.symmL ℝ x w)) = w :=
    (DFunLike.congr_fun hT.symm (T.symmL ℝ x w)).trans
      (Trivialization.continuousLinearMapAt_symmL T hBase w)
  change mfderiv I 𝓘(ℝ) (K z) x (T.symmL ℝ x w) =
    fderiv ℝ (K z ∘ e.symm) (e x) (mfderiv I 𝓘(ℝ, E) e x (T.symmL ℝ x w)) at hm'
  have hvalue := hm'.trans (congrArg (fderiv ℝ (K z ∘ e.symm) (e x)) hw)
  rw [hxy, hd.fderiv] at hvalue
  exact hvalue.symm

/-- Smoothness of the scalar chart Hamiltonian gives smoothness of its native chart field on
the same window. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_of_chart (σ : SmoothTwoForm I M)
    (hσ : σ.IsNondegenerate) (α : M) {D : Set P} (hD : UniqueDiffOn ℝ D)
    {K : P → M → ℝ}
    (hK : ContDiffOn ℝ ∞ (equationHamiltonianInChartAt I α K) (D ×ˢ (extChartAt I α).target)) :
    ContDiffOn ℝ ∞ (σ.hamiltonianVectorFieldInChartAt α K) (D ×ˢ (extChartAt I α).target) := by
  have hS := hD.prod (isOpen_extChartAt_target (I := I) α).uniqueDiffOn
  have hsharp : ContDiffOn ℝ ∞ (fun p : Z ↦ equationChartSharp σ α p.2)
      (D ×ˢ (extChartAt I α).target) :=
    (contDiffOn_equationChartSharp σ hσ α).comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  have hderiv := hK.fderivWithin hS (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  exact (contDiff_equationChartFieldEval.comp_contDiffOn (hsharp.prodMk hderiv)).congr
    (hamiltonianVectorFieldInChartAt_eq_within σ hσ α hK)

section Convergence

variable {κ : Type*} {l : Filter κ}

omit [FiniteDimensional ℝ E] in
private theorem tendstoUniformlyOn_iteratedFDerivWithin_fderivWithin
    {S L : Set Z} (hS : UniqueDiffOn ℝ S) (hLS : L ⊆ S)
    {f : κ → Z → ℝ} {f₀ : Z → ℝ} (r : ℕ)
    (hJet : TendstoUniformlyOn (fun p ↦ iteratedFDerivWithin ℝ (r + 1) (f p) S)
      (iteratedFDerivWithin ℝ (r + 1) f₀ S) l L) :
    TendstoUniformlyOn (fun p ↦ iteratedFDerivWithin ℝ r (fderivWithin ℝ (f p) S) S)
      (iteratedFDerivWithin ℝ r (fderivWithin ℝ f₀ S) S) l L := by
  let e := continuousMultilinearCurryRightEquiv' ℝ r Z ℝ
  have h (g : Z → ℝ) (x : Z) (hx : x ∈ L) :
      iteratedFDerivWithin ℝ r (fderivWithin ℝ g S) S x = e (iteratedFDerivWithin ℝ (r + 1) g S x) := by
    rw [iteratedFDerivWithin_succ_eq_comp_right hS (hLS hx), Function.comp_apply]
    exact (e.apply_symm_apply _).symm
  exact ((e.isometry.uniformContinuous.comp_tendstoUniformlyOn hJet).congr
    (Eventually.of_forall fun p x hx ↦ (h (f p) x hx).symm)).congr_right
      (fun x hx ↦ (h f₀ x hx).symm)

/-- All-order compact-uniform convergence of scalar chart Hamiltonians implies the same
convergence of the native chart vector fields. The source set can include its boundary. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_hamiltonianVectorFieldInChartAt
    (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (α : M)
    {D : Set P} {L : Set Z} (hD : UniqueDiffOn ℝ D) (hL : IsCompact L)
    (hLS : L ⊆ D ×ˢ (extChartAt I α).target)
    {K : κ → P → M → ℝ} {K₀ : P → M → ℝ}
    (hK : ∀ p, ContDiffOn ℝ ∞ (equationHamiltonianInChartAt I α (K p))
      (D ×ˢ (extChartAt I α).target))
    (hK₀ : ContDiffOn ℝ ∞ (equationHamiltonianInChartAt I α K₀) (D ×ˢ (extChartAt I α).target))
    (hJet : ∀ r : ℕ, TendstoUniformlyOn (fun p ↦ iteratedFDerivWithin ℝ r
      (equationHamiltonianInChartAt I α (K p)) (D ×ˢ (extChartAt I α).target))
      (iteratedFDerivWithin ℝ r (equationHamiltonianInChartAt I α K₀)
        (D ×ˢ (extChartAt I α).target)) l L) (r : ℕ) :
    TendstoUniformlyOn (fun p ↦ iteratedFDerivWithin ℝ r (σ.hamiltonianVectorFieldInChartAt α (K p))
      (D ×ˢ (extChartAt I α).target))
      (iteratedFDerivWithin ℝ r (σ.hamiltonianVectorFieldInChartAt α K₀)
        (D ×ˢ (extChartAt I α).target)) l L := by
  let S := D ×ˢ (extChartAt I α).target
  have hS : UniqueDiffOn ℝ S := hD.prod (isOpen_extChartAt_target α).uniqueDiffOn
  let a := fun p : Z ↦ equationChartSharp σ α p.2
  let d := fun p ↦ fderivWithin ℝ (equationHamiltonianInChartAt I α (K p)) S
  let d₀ := fderivWithin ℝ (equationHamiltonianInChartAt I α K₀) S
  have ha : ContDiffOn ℝ ∞ a S :=
    (contDiffOn_equationChartSharp σ hσ α).comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  have hd (p : κ) : ContDiffOn ℝ ∞ (d p) S := (hK p).fderivWithin hS (by simp)
  have hd₀ : ContDiffOn ℝ ∞ d₀ S := hK₀.fderivWithin hS (by simp)
  have hdJet (j : ℕ) : TendstoUniformlyOn (fun p ↦ iteratedFDerivWithin ℝ j (d p) S)
      (iteratedFDerivWithin ℝ j d₀ S) l L :=
    tendstoUniformlyOn_iteratedFDerivWithin_fderivWithin hS hLS j (hJet (j + 1))
  have haJet (j : ℕ) : TendstoUniformlyOn (fun _ : κ ↦ iteratedFDerivWithin ℝ j a S)
      (iteratedFDerivWithin ℝ j a S) l L := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
  have hPair (j : ℕ) := JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_prodMk hS hLS ha hd₀
    (Eventually.of_forall fun p x hx ↦ ⟨ha x (hLS hx), hd p x (hLS hx)⟩) haJet hdJet j
  have h := JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed hS hL hLS isOpen_univ
    contDiff_equationChartFieldEval.contDiffOn (ha.prodMk hd₀) (mapsTo_univ _ _)
    (Eventually.of_forall fun _ ↦ mapsTo_univ _ _)
    (Eventually.of_forall fun p x hx ↦ (ha.prodMk (hd p)) x (hLS hx)) hPair r
  refine (h.congr ?_).congr_right ?_
  · exact Eventually.of_forall fun p x hx ↦ (iteratedFDerivWithin_congr
      (hamiltonianVectorFieldInChartAt_eq_within σ hσ α (hK p)) (hLS hx) r).symm
  · exact fun x hx ↦ (iteratedFDerivWithin_congr
      (hamiltonianVectorFieldInChartAt_eq_within σ hσ α hK₀) (hLS hx) r).symm

/-- On an open source window the same estimates give ordinary `C^n` convergence at every point. -/
theorem tendstoContDiffAt_hamiltonianVectorFieldInChartAt_of_chart
    (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (α : M) {D : Set P} (hD : IsOpen D)
    {K : κ → P → M → ℝ} {K₀ : P → M → ℝ}
    (hK : ∀ p, ContDiffOn ℝ ∞ (equationHamiltonianInChartAt I α (K p))
      (D ×ˢ (extChartAt I α).target))
    (hK₀ : ContDiffOn ℝ ∞ (equationHamiltonianInChartAt I α K₀) (D ×ˢ (extChartAt I α).target))
    (hJet : ∀ (r : ℕ) (L : Set Z), IsCompact L → L ⊆ D ×ˢ (extChartAt I α).target →
      TendstoUniformlyOn (fun p ↦ iteratedFDerivWithin ℝ r (equationHamiltonianInChartAt I α (K p))
        (D ×ˢ (extChartAt I α).target))
        (iteratedFDerivWithin ℝ r (equationHamiltonianInChartAt I α K₀)
          (D ×ˢ (extChartAt I α).target)) l L)
    (n : ℕ) {q : Z} (hq : q ∈ D ×ˢ (extChartAt I α).target) :
    TendstoContDiffAt ℝ n (fun p ↦ σ.hamiltonianVectorFieldInChartAt α (K p))
      (σ.hamiltonianVectorFieldInChartAt α K₀) l q := by
  let S := D ×ˢ (extChartAt I α).target
  have hS : IsOpen S := hD.prod (isOpen_extChartAt_target α)
  have hX₀ := contDiffOn_hamiltonianVectorFieldInChartAt_of_chart σ hσ α hD.uniqueDiffOn hK₀
  have hCont (k : ℕ) : ContinuousOn (iteratedFDeriv ℝ k (σ.hamiltonianVectorFieldInChartAt α K₀)) S :=
    (hX₀.continuousOn_iteratedFDerivWithin (by simp) hS.uniqueDiffOn).congr
      (fun x hx ↦ (iteratedFDerivWithin_of_isOpen k hS hx).symm)
  apply (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn hS (fun k _ ↦ hCont k)).2 _ q hq
  intro k _
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hS]
  intro L hLS hL
  refine ((tendstoUniformlyOn_iteratedFDerivWithin_hamiltonianVectorFieldInChartAt σ hσ α
    hD.uniqueDiffOn hL hLS hK hK₀ (fun r ↦ hJet r L hL hLS) k).congr ?_).congr_right ?_
  · exact Eventually.of_forall fun _ x hx ↦ iteratedFDerivWithin_of_isOpen k hS (hLS hx)
  · exact fun x hx ↦ iteratedFDerivWithin_of_isOpen k hS (hLS hx)

end Convergence

end JainFirst.Unconditional.Extraction.SmallEnergy
