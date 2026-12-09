module

public import JainFirst.CompactnessG3dFamily
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart.Family
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Convergence of coordinate almost complex structures

Changing target charts loses one spatial derivative. The public conjugation theorem gives
C² convergence for the coordinate fields of C³-converging charts, including moving charts.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem extended_source (x : M) :
    (extChartPartialDiffeomorph I 3 x).source = (extChartAt I x).source := by
  rw [extChartPartialDiffeomorph_source, (isOpen_extChartAt_target x).interior_eq]
  exact inter_eq_left.mpr (extChartAt I x).mapsTo

private theorem extended_target (x : M) :
    (extChartPartialDiffeomorph I 3 x).target = (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_target, (isOpen_extChartAt_target x).interior_eq]

/-- A target chart read through a fixed extended chart, from adapted coordinates to the
ambient model space. -/
@[expose] def chartTransition (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) :
    PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V E 3 :=
  ψ.symm.trans (extChartPartialDiffeomorph I 3 x)

omit [I.Boundaryless] in
private theorem chartTransition_apply (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) :
    ⇑(chartTransition x ψ) = extChartAt I x ∘ ψ.symm := by
  rw [chartTransition, PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph]

omit [I.Boundaryless] in
private theorem chartTransition_symm_apply (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) :
    ⇑(chartTransition x ψ).symm = ψ ∘ (extChartAt I x).symm := by
  rw [chartTransition, PartialDiffeomorph.coe_trans_symm]
  funext z
  exact congrArg ψ (extChartPartialDiffeomorph_symm_apply I 3 x z)

private theorem mem_extChart_target_of_mem_transition (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) {z : V} (hz : z ∈ (chartTransition x ψ).source) :
    chartTransition x ψ z ∈ (extChartAt I x).target := by
  have h := (chartTransition x ψ).map_source hz
  rw [chartTransition, PartialDiffeomorph.trans_target, extended_target] at h
  exact h.1

private theorem pushedForward_eq (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (J : SmoothAlmostComplexStructure I M) {y : V} (hy : y ∈ (chartTransition x ψ).source) :
    let a := chartTransition x ψ
    J.chartPushforward ψ.toOpenPartialHomeomorph y =
      (fderiv ℝ a.symm (a y)).comp ((J.inChart x (a y)).comp (fderiv ℝ a y)) := by
  let a := chartTransition x ψ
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
    rw [chartTransition, PartialDiffeomorph.trans_source, extended_source] at h
    filter_upwards [isOpen_extChartAt_source (I := I) x |>.mem_nhds h.2] with z hz
    change ψ z = a.symm (extChartAt I x z)
    rw [chartTransition_symm_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  · filter_upwards [a.open_source.mem_nhds hy] with z hz
    have h : z ∈ (chartTransition x ψ).source := hz
    rw [chartTransition, PartialDiffeomorph.trans_source, extended_source] at h
    change ψ.symm z = (extChartAt I x).symm (a z)
    rw [chartTransition_apply, Function.comp_apply, (extChartAt I x).left_inv h.2]

private theorem contDiffAt_transition (a : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V E 3)
    {y : V} (hy : y ∈ a.source) : ContDiffAt ℝ 3 a y :=
  (contMDiffOn_iff_contDiffOn.mp a.contMDiffOn).contDiffAt (a.open_source.mem_nhds hy)

omit [I.Boundaryless] in
/-- The within-domain Cauchy–Riemann equation is preserved by a C³ target chart,
including at a boundary point of a domain with unique within derivatives. -/
theorem chart_cauchyRiemann (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (J : SmoothAlmostComplexStructure I M) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S)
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

/-- The coordinate field in a converging family of charts converges in spatial C².
Both directions of the coordinate change are assumed to converge in spatial C³. -/
theorem tendstoContDiffAt_chartPushforward {P : Type*} {l : Filter P}
    {x : M} {ψ : P → PartialDiffeomorph I 𝓘(ℝ, V) M V 3}
    {ψ₀ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3}
    {J : P → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    {y : V} (hy : y ∈ (chartTransition x ψ₀).source)
    (hye : ∀ᶠ q in l ×ˢ 𝓝 y, q.2 ∈ (chartTransition x (ψ q.1)).source)
    (ha : TendstoContDiffAt ℝ 3 (fun p ↦ chartTransition x (ψ p) : P → V → E)
      (chartTransition x ψ₀) l y)
    (hb : TendstoContDiffAt ℝ 3 (fun p ↦ (chartTransition x (ψ p)).symm : P → E → V)
      (chartTransition x ψ₀).symm l (chartTransition x ψ₀ y))
    (hJ : TendstoContDiffAt ℝ 2 (fun p ↦ (J p).inChart x) (J₀.inChart x) l
      (chartTransition x ψ₀ y)) :
    TendstoContDiffAt ℝ 2 (fun p ↦ (J p).chartPushforward (ψ p).toOpenPartialHomeomorph)
      (J₀.chartPushforward ψ₀.toOpenPartialHomeomorph) l y := by
  let a (p : P) := chartTransition x (ψ p)
  let a₀ := chartTransition x ψ₀
  have ha₀ := contDiffAt_transition a₀ hy
  have hae := hye.mono fun p h ↦ contDiffAt_transition (a p.1) h
  have hbe := hye.mono fun p h ↦
    contDiffAt_transition (a p.1).symm ((a p.1).map_source h)
  have hj₀ := ((J₀.contDiffOn_inChart x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChart_target_of_mem_transition x ψ₀ hy))).of_le
        (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hje := hye.mono fun p h ↦ (((J p.1).contDiffOn_inChart x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChart_target_of_mem_transition x _ h))).of_le
        (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have h := tendstoContDiffAt_conjugatedCoordinateField hb ha hJ hbe hae hje
    (contDiffAt_transition a₀.symm (a₀.map_source hy)) ha₀ hj₀
  refine h.congr_of_eventuallyEq
    (hye.mono fun p hp ↦ (pushedForward_eq x _ _ hp).symm) ?_
  exact eventually_of_mem (a₀.open_source.mem_nhds hy)
    (fun z hz ↦ (pushedForward_eq x _ _ hz).symm)

section Adapted

variable [FiniteDimensional ℝ E] {F H' N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {i : N → M}

/-- A spatially C³-converging sequence has adapted C³ charts in a common source window
and a common target window. Both coordinate directions converge in C³. Initial indices
may use the limit chart as a placeholder; all adaptation assertions hold eventually. -/
theorem exists_converging_adaptedCharts (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀) (x : N)
    (hconv : ∀ z ∈ (extChartAt I (i x)).target,
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart (i x)) (J₀.inChart (i x)) atTop z) :
    ∃ (ψ₀ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) 3)
      (ψ : ℕ → PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) 3)
      (S : Set E) (T : Set (F × F)),
      IsAdaptedChart (J₀.toContMDiff 3) (range i) ψ₀.toOpenPartialHomeomorph ∧
      i x ∈ ψ₀.source ∧ ψ₀.source ⊆ (extChartAt I (i x)).source ∧
      IsOpen S ∧ extChartAt I (i x) (i x) ∈ S ∧ S ⊆ (extChartAt I (i x)).target ∧
      MapsTo (extChartAt I (i x)).symm S ψ₀.source ∧
      IsOpen T ∧ ψ₀ (i x) ∈ T ∧ T ⊆ ψ₀.target ∧
      (∀ᶠ n in atTop, IsAdaptedChart ((J n).toContMDiff 3) (range i)
        (ψ n).toOpenPartialHomeomorph ∧ i x ∈ (ψ n).source ∧
        (ψ n).source ⊆ (extChartAt I (i x)).source ∧ ψ n (i x) = ψ₀ (i x) ∧
        T ⊆ (ψ n).target ∧ MapsTo (extChartAt I (i x)).symm S (ψ n).source) ∧
      (∀ y ∈ T, TendstoContDiffAt ℝ 3 (fun n ↦ extChartAt I (i x) ∘ (ψ n).symm)
        (extChartAt I (i x) ∘ ψ₀.symm) atTop y) ∧
      ∀ z ∈ S, TendstoContDiffAt ℝ 3 (fun n ↦ ψ n ∘ (extChartAt I (i x)).symm)
        (ψ₀ ∘ (extChartAt I (i x)).symm) atTop z := by
  classical
  let : Nonempty N := ⟨x⟩
  have hTR : IsTotallyRealEmbedding I' I ∞
      (J₀.toContMDiff 3).almostComplexStructureAt i :=
    hL.isTotallyRealEmbedding_of_tames fun y v hv ↦ by
      simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply] using
        (SmoothTwoForm.tames_iff.mp hJ₀) (i y) v hv
  have hc : ∀ᶠ y in 𝓝 x, TendstoContDiffAt ℝ 3
      (fun n ↦ ((J n).toContMDiff 3).inChart (i x)) ((J₀.toContMDiff 3).inChart (i x))
      atTop (extChartAt I (i x) (i y)) := by
    have hm := hL.isImmersion.contMDiff.continuous.tendsto x
      ((isOpen_extChartAt_source (I := I) (i x)).mem_nhds (mem_extChartAt_source (i x)))
    filter_upwards [hm] with y hy
    simpa only [SmoothAlmostComplexStructure.toContMDiff_inChart] using
      hconv _ ((extChartAt I (i x)).map_source hy)
  obtain ⟨θ₀, θ, T, S, hx₀, hs₀, had₀, hev, hT, hxT, hT₀, ha,
    hS, hxS, hSχ, hSm, hb⟩ :=
    hTR.exists_adaptedChart_family (ℓ := 3) (by decide) (by norm_num) x hc
  let ψ₀ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) 3 :=
    { θ₀ with
      contMDiffOn_toFun := had₀.contMDiffOn
      contMDiffOn_invFun := had₀.contMDiffOn_symm }
  let ψ (n : ℕ) : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) 3 :=
    if h : IsAdaptedChart ((J n).toContMDiff 3) (range i) (θ n) then
      { θ n with
        contMDiffOn_toFun := h.contMDiffOn
        contMDiffOn_invFun := h.contMDiffOn_symm }
    else ψ₀
  have he : ∀ᶠ n in atTop, (ψ n).toOpenPartialHomeomorph = θ n := by
    filter_upwards [hev] with n hn
    dsimp only [ψ]
    rw [dite_eq_left hn.2.2.1]
    exact OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
  refine ⟨ψ₀, ψ, S, T, had₀, hx₀, hs₀, hS, hxS, hSχ, hSm, hT, hxT, hT₀, ?_, ?_, ?_⟩
  · filter_upwards [hev, he] with n hn heq
    change IsAdaptedChart _ _ (ψ n).toOpenPartialHomeomorph ∧
      i x ∈ (ψ n).toOpenPartialHomeomorph.source ∧
      (ψ n).toOpenPartialHomeomorph.source ⊆ (extChartAt I (i x)).source ∧
      (ψ n).toOpenPartialHomeomorph (i x) = θ₀ (i x) ∧
      T ⊆ (ψ n).toOpenPartialHomeomorph.target ∧
      MapsTo (extChartAt I (i x)).symm S (ψ n).toOpenPartialHomeomorph.source
    rw [heq]
    exact ⟨hn.2.2.1, hn.1, hn.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2⟩
  · intro y hy
    exact (ha y hy).congr (he.mono fun n hn ↦ by rw [← hn]; rfl)
  · intro z hz
    exact (hb z hz).congr (he.mono fun n hn ↦ by rw [← hn]; rfl)

end Adapted

end JainFirst.HigherConvergence
