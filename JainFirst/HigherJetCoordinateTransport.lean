module

public import JainFirst.HigherJetAdaptedCharts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Higher-order transport in moving target coordinates

The derivative and conjugation rules for continuously converging families apply at
arbitrary finite order. Smooth target charts therefore transport smoothly converging
almost complex structures without choosing a new coordinate window for each order.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

variable {E F G X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Passing from a converging family to its derivative loses one finite order. -/
theorem tendstoContDiffAt_fderiv_order {ι : Type*} {l : Filter ι} {k : ℕ}
    {f : ι → E → F} {f₀ : E → F} {x : E}
    (hf : TendstoContDiffAt ℝ (k + 1) f f₀ l x) :
    TendstoContDiffAt ℝ k (fun n ↦ fderiv ℝ (f n)) (fderiv ℝ f₀) l x := by
  rw [tendstoContDiffAt_iff]
  intro j hj
  let C := continuousMultilinearCurryRightEquiv' ℝ j E F
  have hc (g : E → F) (y : E) :
      C (iteratedFDeriv ℝ (j + 1) g y) = iteratedFDeriv ℝ j (fderiv ℝ g) y := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact C.apply_symm_apply _
  simpa only [Function.comp_def, hc] using
    (C.continuous.tendsto _).comp (hf.tendsto_iteratedFDeriv (Nat.add_le_add_right hj 1))

private theorem tendstoContDiffAt_clm_comp {k : ℕ} {ι : Type*} {l : Filter ι} {x : X}
    {f : ι → X → F →L[ℝ] G} {f₀ : X → F →L[ℝ] G}
    {g : ι → X → E →L[ℝ] F} {g₀ : X → E →L[ℝ] F}
    (hf : TendstoContDiffAt ℝ k f f₀ l x) (hg : TendstoContDiffAt ℝ k g g₀ l x)
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f p.1) p.2)
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ k (g p.1) p.2)
    (hf₀ : ContDiffAt ℝ k f₀ x) (hg₀ : ContDiffAt ℝ k g₀ x) :
    TendstoContDiffAt ℝ k (fun n y ↦ (f n y).comp (g n y))
      (fun y ↦ (f₀ y).comp (g₀ y)) l x := by
  let C : (F →L[ℝ] G) × (E →L[ℝ] F) → E →L[ℝ] G := fun p ↦ p.1.comp p.2
  have hc : ContDiff ℝ k C := contDiff_fst.clm_comp contDiff_snd
  exact hc.contDiffAt.tendstoContDiffAt_const.comp (hf.prodMk hg hfd hgd hf₀ hg₀)
    (Eventually.of_forall fun _ ↦ hc.contDiffAt)
    ((hfd.and hgd).mono fun _ h ↦ h.1.prodMk h.2) hc.contDiffAt (hf₀.prodMk hg₀)

/-- Convergence through order `k + 1` of both coordinate maps and through order `k`
of the field imply convergence through order `k` of the conjugated field. The
regularity hypotheses are imposed along the coordinate graphs, so the maps can be
defined on varying open coordinate windows. -/
theorem tendstoContDiffAt_conjugatedCoordinateField_order {k : ℕ} {ι : Type*} {l : Filter ι} {x : F}
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → E} {g₀ : F → E}
    {A : ι → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hf : TendstoContDiffAt ℝ (k + 1) f f₀ l (g₀ x))
    (hg : TendstoContDiffAt ℝ (k + 1) g g₀ l x)
    (hA : TendstoContDiffAt ℝ k A A₀ l (g₀ x))
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ (k + 1) (f p.1) (g p.1 p.2))
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ (k + 1) (g p.1) p.2)
    (hAd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ k (A p.1) (g p.1 p.2))
    (hf₀ : ContDiffAt ℝ (k + 1) f₀ (g₀ x)) (hg₀ : ContDiffAt ℝ (k + 1) g₀ x)
    (hA₀ : ContDiffAt ℝ k A₀ (g₀ x)) :
    TendstoContDiffAt ℝ k
      (fun n y ↦ (fderiv ℝ (f n) (g n y)).comp ((A n (g n y)).comp (fderiv ℝ (g n) y)))
      (fun y ↦ (fderiv ℝ f₀ (g₀ y)).comp ((A₀ (g₀ y)).comp (fderiv ℝ g₀ y))) l x := by
  have hg₂ := hg.of_le (Nat.le_succ k)
  have hgd₂ := hgd.mono fun _ h ↦ h.of_le
    (show (k : ℕ∞ω) ≤ k + 1 by exact_mod_cast Nat.le_succ k)
  have hg₀₂ := hg₀.of_le
    (show (k : ℕ∞ω) ≤ k + 1 by exact_mod_cast Nat.le_succ k)
  have hfd' := hfd.mono fun _ h ↦ h.fderiv_right (m := k) (by norm_cast)
  have hf₀' := hf₀.fderiv_right (m := k) (by norm_cast)
  have hgd' := hgd.mono fun _ h ↦ h.fderiv_right (m := k) (by norm_cast)
  have hg₀' := hg₀.fderiv_right (m := k) (by norm_cast)
  have hAg := hA.comp hg₂ hAd hgd₂ hA₀ hg₀₂
  have hAgd := (hAd.and hgd₂).mono fun p h ↦ h.1.comp p.2 h.2
  have hAg₀ := hA₀.comp x hg₀₂
  have hB := tendstoContDiffAt_clm_comp hAg (tendstoContDiffAt_fderiv_order hg)
    hAgd hgd' hAg₀ hg₀'
  have hBd := (hAgd.and hgd').mono fun _ h ↦ h.1.clm_comp h.2
  exact tendstoContDiffAt_clm_comp
    ((tendstoContDiffAt_fderiv_order hf).comp hg₂ hfd' hgd₂ hf₀' hg₀₂) hB
    ((hfd'.and hgd₂).mono fun p h ↦ h.1.comp p.2 h.2) hBd
    (hf₀'.comp x hg₀₂) (hAg₀.clm_comp hg₀')


variable {H M V : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem extended_source (x : M) :
    (extChartPartialDiffeomorph I ∞ x).source = (extChartAt I x).source := by
  rw [extChartPartialDiffeomorph_source, (isOpen_extChartAt_target x).interior_eq]
  exact inter_eq_left.mpr (extChartAt I x).mapsTo

private theorem extended_target (x : M) :
    (extChartPartialDiffeomorph I ∞ x).target = (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_target, (isOpen_extChartAt_target x).interior_eq]

/-- A target chart read through a fixed extended chart, from adapted coordinates to the
ambient model space. -/
@[expose] def smoothChartTransition (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) :
    PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V E ∞ :=
  ψ.symm.trans (extChartPartialDiffeomorph I ∞ x)

omit [I.Boundaryless] in
private theorem smoothChartTransition_apply (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) :
    ⇑(smoothChartTransition x ψ) = extChartAt I x ∘ ψ.symm := by
  rw [smoothChartTransition, PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph]

omit [I.Boundaryless] in
private theorem smoothChartTransition_symm_apply (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) :
    ⇑(smoothChartTransition x ψ).symm = ψ ∘ (extChartAt I x).symm := by
  rw [smoothChartTransition, PartialDiffeomorph.coe_trans_symm]
  funext z
  exact congrArg ψ (extChartPartialDiffeomorph_symm_apply I ∞ x z)

private theorem mem_extChart_target_of_mem_transition (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {z : V} (hz : z ∈ (smoothChartTransition x ψ).source) :
    smoothChartTransition x ψ z ∈ (extChartAt I x).target := by
  have h := (smoothChartTransition x ψ).map_source hz
  rw [smoothChartTransition, PartialDiffeomorph.trans_target, extended_target] at h
  exact h.1

private theorem pushedForward_eq (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (J : SmoothAlmostComplexStructure I M) {y : V} (hy : y ∈ (smoothChartTransition x ψ).source) :
    let a := smoothChartTransition x ψ
    J.chartPushforward ψ.toOpenPartialHomeomorph y =
      (fderiv ℝ a.symm (a y)).comp ((J.inChart x (a y)).comp (fderiv ℝ a y)) := by
  let a := smoothChartTransition x ψ
  have haz := mem_extChart_target_of_mem_transition x ψ hy
  have hd : DifferentiableAt ℝ a y := (contMDiffOn_iff_contDiffOn.mp a.contMDiffOn
    |>.contDiffAt (a.open_source.mem_nhds hy)).differentiableAt (by norm_num)
  have hds : DifferentiableAt ℝ a.symm (a y) :=
    (contMDiffOn_iff_contDiffOn.mp a.symm.contMDiffOn
      |>.contDiffAt (a.open_target.mem_nhds (a.map_source hy))).differentiableAt (by norm_num)
  rw [← J.toContMDiff_chartPushforward 2, ← J.toContMDiff_inChart (n := 2)]
  suffices h : (J.toContMDiff 2).chartPushforward ψ.toOpenPartialHomeomorph y =
      a.toOpenPartialHomeomorph.pullbackEnd ((J.toContMDiff 2).inChart x) y by
    rw [OpenPartialHomeomorph.pullbackEnd_def] at h
    exact h
  refine (J.toContMDiff 2).chartPushforward_eq_pullbackEnd_inChart x
    ψ.toOpenPartialHomeomorph a.toOpenPartialHomeomorph haz ?_ ?_ hd hds
  · have h := hy
    rw [smoothChartTransition, PartialDiffeomorph.trans_source, extended_source] at h
    filter_upwards [isOpen_extChartAt_source (I := I) x |>.mem_nhds h.2] with z hz
    change ψ z = a.symm (extChartAt I x z)
    rw [smoothChartTransition_symm_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  · filter_upwards [a.open_source.mem_nhds hy] with z hz
    have h : z ∈ (smoothChartTransition x ψ).source := hz
    rw [smoothChartTransition, PartialDiffeomorph.trans_source, extended_source] at h
    change ψ.symm z = (extChartAt I x).symm (a z)
    rw [smoothChartTransition_apply, Function.comp_apply, (extChartAt I x).left_inv h.2]

private theorem contDiffAt_transition (a : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V E ∞)
    {y : V} (hy : y ∈ a.source) : ContDiffAt ℝ ∞ a y :=
  (contMDiffOn_iff_contDiffOn.mp a.contMDiffOn).contDiffAt (a.open_source.mem_nhds hy)

omit [I.Boundaryless] in
/-- The within-domain Cauchy–Riemann equation is preserved by a smooth target chart,
including at a boundary point of a domain with unique within derivatives. -/
theorem smooth_chart_cauchyRiemann (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (J : SmoothAlmostComplexStructure I M) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u S)
    (hm : MapsTo u S ψ.source)
    (hCR : ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) :
    ∀ z ∈ S, fderivWithin ℝ (ψ ∘ u) S z Complex.I =
      J.chartPushforward ψ.toOpenPartialHomeomorph (ψ (u z))
        (fderivWithin ℝ (ψ ∘ u) S z 1) := by
  intro z hz
  have hdψ := ψ.mdifferentiableAt (by norm_num) (hm hz)
  have hdψs := ψ.symm.mdifferentiableAt (by norm_num) (ψ.map_source (hm hz))
  have hchain := mfderivWithin_comp (u := univ) z hdψ.mdifferentiableWithinAt
    (hu.mdifferentiableOn (by norm_num) z hz) (mapsTo_univ _ _) (hS.uniqueMDiffOn z hz)
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hchain
  have hd (v : ℂ) : fderivWithin ℝ (ψ ∘ u) S z v =
      mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z v) :=
    DFunLike.congr_fun hchain (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  have hJ := (J.toContMDiff 3).mfderiv_comp_toEndomorphism
    ψ.toOpenPartialHomeomorph (hm hz) hdψ hdψs
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hJ
  rw [hd Complex.I, hd 1, hCR z hz]
  exact congrArg
    (fun L : TangentSpace I (u z) →L[ℝ] TangentSpace 𝓘(ℝ, V) (ψ (u z)) ↦
      (L (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ)) : V)) hJ

/-- Smooth target charts transport convergence through every finite order.
Both coordinate directions need one more derivative than the transported field. -/
theorem tendstoContDiffAt_smooth_chartPushforward {k : ℕ} {P : Type*} {l : Filter P}
    {x : M} {ψ : P → PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}
    {ψ₀ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞}
    {J : P → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    {y : V} (hy : y ∈ (smoothChartTransition x ψ₀).source)
    (hye : ∀ᶠ q in l ×ˢ 𝓝 y, q.2 ∈ (smoothChartTransition x (ψ q.1)).source)
    (ha : TendstoContDiffAt ℝ (k + 1) (fun p ↦ smoothChartTransition x (ψ p) : P → V → E)
      (smoothChartTransition x ψ₀) l y)
    (hb : TendstoContDiffAt ℝ (k + 1) (fun p ↦ (smoothChartTransition x (ψ p)).symm : P → E → V)
      (smoothChartTransition x ψ₀).symm l (smoothChartTransition x ψ₀ y))
    (hJ : TendstoContDiffAt ℝ k (fun p ↦ (J p).inChart x) (J₀.inChart x) l
      (smoothChartTransition x ψ₀ y)) :
    TendstoContDiffAt ℝ k (fun p ↦ (J p).chartPushforward (ψ p).toOpenPartialHomeomorph)
      (J₀.chartPushforward ψ₀.toOpenPartialHomeomorph) l y := by
  let a (p : P) := smoothChartTransition x (ψ p)
  let a₀ := smoothChartTransition x ψ₀
  have ha₀ := (contDiffAt_transition a₀ hy).of_le
    (show (k + 1 : ℕ∞ω) ≤ ∞ by simp)
  have hae : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ (k + 1) (a p.1) p.2 :=
    hye.mono fun p h ↦ (contDiffAt_transition (a p.1) h).of_le (by simp)
  have hbe : ∀ᶠ p in l ×ˢ 𝓝 y, ContDiffAt ℝ (k + 1) (a p.1).symm (a p.1 p.2) :=
    hye.mono fun p h ↦
    (contDiffAt_transition (a p.1).symm ((a p.1).map_source h)).of_le (by simp)
  have hj₀ := ((J₀.contDiffOn_inChart x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChart_target_of_mem_transition x ψ₀ hy))).of_le
        (show (k : ℕ∞ω) ≤ ∞ by simp)
  have hje := hye.mono fun p h ↦ (((J p.1).contDiffOn_inChart x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChart_target_of_mem_transition x _ h))).of_le
        (show (k : ℕ∞ω) ≤ ∞ by simp)
  have h := tendstoContDiffAt_conjugatedCoordinateField_order hb ha hJ hbe hae hje
    ((contDiffAt_transition a₀.symm (a₀.map_source hy)).of_le (by simp)) ha₀ hj₀
  refine h.congr_of_eventuallyEq
    (hye.mono fun p hp ↦ (pushedForward_eq x _ _ hp).symm) ?_
  exact eventually_of_mem (a₀.open_source.mem_nhds hy)
    (fun z hz ↦ (pushedForward_eq x _ _ hz).symm)


end JainFirst.HigherConvergence
