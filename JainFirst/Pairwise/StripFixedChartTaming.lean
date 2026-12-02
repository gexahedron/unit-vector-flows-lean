module

public import JainFirst.Floer.Strip
public import JainFirst.LagrangianBoundaryEnergy
import all JainFirst.LagrangianBoundaryEnergy
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import all Mathlib.Geometry.Manifold.VectorBundle.Tangent
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Taming in a fixed native chart

This fixed-chart construction uses the given almost complex family and the
given two-form directly. Compactness supplies a positive lower bound for its
tame quadratic form. There is no Hamiltonian flow, untwisting, or capping
construction in the dependency path.
-/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.FixedChart

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Iᵂ" => 𝓘(ℝ, W)

/-- The actual vertical endomorphism in a chart at time and coordinate value. -/
@[expose]
def chordEndChartStructure
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) (q : ℝ × W) : W →L[ℝ] W :=
  let x := ψ.symm q.2
  let A : TangentSpace I x →L[ℝ] W := mfderiv I Iᵂ ψ x
  let B : W →L[ℝ] TangentSpace I x := mfderiv Iᵂ I ψ.symm q.2
  A.comp ((F.tangentEndomorphism (q.1, x)).comp B)

/-- The chart coefficient is continuous jointly in time and the coordinate value. -/
theorem continuousOn_chordEndChartStructure
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) :
    ContinuousOn (chordEndChartStructure F ψ) (univ ×ˢ ψ.target) := by
  refine (continuousOn_clm_apply (f := chordEndChartStructure F ψ)).2 ?_
  intro w
  let U := (univ : Set ℝ) ×ˢ ψ.target
  let x (q : ℝ × W) := ψ.symm q.2
  let B (q : ℝ × W) : TangentSpace I (x q) := mfderiv Iᵂ I ψ.symm q.2 w
  have hinput : Continuous (fun q : ℝ × W ↦ (⟨q.2, w⟩ : TangentBundle Iᵂ W)) :=
    (tangentBundleModelSpaceHomeomorph Iᵂ).symm.continuous.comp
      (continuous_snd.prodMk continuous_const)
  have hψs := ψ.symm.contMDiffOn.continuousOn_tangentMapWithin (by simp)
    ψ.open_target.uniqueMDiffOn
  have hB : ContinuousOn (fun q ↦ (⟨x q, B q⟩ : TangentBundle I M)) U := by
    have hmap : MapsTo (fun q : ℝ × W ↦ (⟨q.2, w⟩ : TangentBundle Iᵂ W))
        U ((π W (TangentSpace Iᵂ)) ⁻¹' ψ.symm.source) :=
      fun _ hq ↦ hq.2
    apply (hψs.comp hinput.continuousOn hmap).congr
    intro q hq
    change (⟨x q, mfderiv Iᵂ I ψ.symm q.2 w⟩ : TangentBundle I M) =
      ⟨x q, mfderivWithin Iᵂ I ψ.symm ψ.target q.2 w⟩
    rw [mfderivWithin_of_mem_nhds (ψ.open_target.mem_nhds hq.2)]
  have hx : ContinuousOn x U :=
    ψ.symm.contMDiffOn.continuousOn.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  let C (q : ℝ × W) : TangentSpace I (x q) := F.tangentEndomorphism (q.1, x q) (B q)
  have hC : ContinuousOn (fun q ↦ (⟨x q, C q⟩ : TangentBundle I M)) U :=
    (F.contMDiff_tangentEndomorphism.continuous.comp_continuousOn
      (continuous_fst.continuousOn.prodMk hx)).clm_bundle_apply hB
  have hψ := ψ.contMDiffOn.continuousOn_tangentMapWithin (by simp)
    ψ.open_source.uniqueMDiffOn
  have hA : ContinuousOn (fun q : ℝ × W ↦
      (⟨ψ (x q), mfderiv I Iᵂ ψ (x q) (C q)⟩ : TangentBundle Iᵂ W)) U := by
    apply (hψ.comp hC (fun _ hq ↦ ψ.map_target hq.2)).congr
    intro q hq
    change (⟨ψ (x q), mfderiv I Iᵂ ψ (x q) (C q)⟩ : TangentBundle Iᵂ W) =
      ⟨ψ (x q), mfderivWithin I Iᵂ ψ ψ.source (x q) (C q)⟩
    have hq' : x q ∈ ψ.source := ψ.map_target hq.2
    rw [mfderivWithin_of_mem_nhds (ψ.open_source.mem_nhds hq')]
  exact (contMDiff_snd_tangentBundle_modelSpace W Iᵂ (n := 0)).continuous.comp_continuousOn hA

omit [FiniteDimensional ℝ W] in
/-- The coordinate coefficient intertwines the actual tangent endomorphism with
the forward chart differential, at every point of its source. -/
theorem chordEndChartStructure_mfderiv
    (F : ContMDiffAlmostComplexStructureFamily I M (𝓘(ℝ)) ℝ ⊤)
    (ψ : PartialDiffeomorph I Iᵂ M W ∞) (t : ℝ) {x : M} (hx : x ∈ ψ.source)
    (v : TangentSpace I x) :
    chordEndChartStructure F ψ (t, ψ x) (mfderiv I Iᵂ ψ x v) =
      mfderiv I Iᵂ ψ x (F.tangentEndomorphism (t, x) v) := by
  have he : (mfderiv Iᵂ I ψ.symm (ψ x) (mfderiv I Iᵂ ψ x v) : E) = v :=
    ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hx v
  have hx' := ψ.left_inv hx
  change mfderiv I Iᵂ ψ (ψ.symm (ψ x)) (F.tangentEndomorphism (t, ψ.symm (ψ x))
    (mfderiv Iᵂ I ψ.symm (ψ x) (mfderiv I Iᵂ ψ x v))) = _
  exact (congrArg (fun w : E ↦ (mfderiv I Iᵂ ψ (ψ.symm (ψ x))
    (F.tangentEndomorphism (t, ψ.symm (ψ x)) w) : W)) he).trans
    (congrArg (fun z : M ↦ (mfderiv I Iᵂ ψ z (F.tangentEndomorphism (t, z) v) : W)) hx')

end JainFirst.Floer.FixedChart

namespace JainFirst.Floer.FixedChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M}

local notation "Iᵥ" => 𝓘(ℝ, V)

omit [I.Boundaryless] in
/-- A compact region of the actual straightened chart has a uniform
coercivity constant for its own coordinate symplectic form. The chart
may have a varying pulled-back two-form. -/
theorem exists_stripChart_uniform_taming
    (D : StripData form) (ψ : PartialDiffeomorph I Iᵥ M V ∞)
    {K : Set V} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ c > 0, ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ y ∈ K, ∀ v : V,
      c * ‖v‖ ^ 2 ≤ boundaryChartForm form ψ y
        ![v, chordEndChartStructure D.complexStructure ψ (t, y) v] := by
  let J := chordEndChartStructure D.complexStructure ψ
  let σ := boundaryChartForm form ψ
  have hpos (t : ℝ) (y : V) (hy : y ∈ K) (v : V) (hv : v ≠ 0) :
      0 < σ y ![v, J (t, y) v] := by
    let x := ψ.symm y
    let w := mfderiv Iᵥ I ψ.symm y v
    have hy' := hKψ hy
    have hx : x ∈ ψ.source := ψ.map_target hy'
    have hψx : ψ x = y := ψ.right_inv hy'
    have hread : mfderiv I Iᵥ ψ x w = v :=
      ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hy' v
    have hw : w ≠ 0 := by
      intro h
      rw [h, map_zero] at hread
      exact hv hread.symm
    conv_rhs => rw [← hread, ← hψx]
    rw [show J = chordEndChartStructure D.complexStructure ψ from rfl,
      chordEndChartStructure_mfderiv D.complexStructure ψ t hx,
      boundaryChartForm_apply_mfderiv form ψ hx]
    exact D.tame t x w hw
  let T := Icc (0 : ℝ) 1 ×ˢ K
  let S := T ×ˢ sphere (0 : V) 1
  let f (x : (ℝ × V) × V) := σ x.1.2 ![x.2, J x.1 x.2]
  have hS : IsCompact S := (isCompact_Icc.prod hK).prod (isCompact_sphere _ _)
  have hf : ContinuousOn f S := by
    have hσ := (contDiffOn_boundaryChartForm form ψ).continuousOn.comp
      (continuous_snd.comp continuous_fst).continuousOn
      (show MapsTo (fun x : (ℝ × V) × V ↦ x.1.2) S ψ.target from fun _ hx ↦ hKψ hx.1.2)
    have hJ := (continuousOn_chordEndChartStructure D.complexStructure ψ
      ).comp continuous_fst.continuousOn
      (show MapsTo Prod.fst S (univ ×ˢ ψ.target) from fun _ hx ↦ ⟨mem_univ _, hKψ hx.1.2⟩)
    exact continuousOn_applyTwo hσ continuous_snd.continuousOn (hJ.clm_apply continuous_snd.continuousOn)
  have hmin : ∃ c > 0, ∀ x ∈ S, c ≤ f x := by
    by_cases h : S.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn h hf
      have hn : ‖x.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hx.2
      have hx₀ : x.2 ≠ 0 := by
        intro h
        rw [h, norm_zero] at hn
        exact zero_ne_one hn
      exact ⟨f x, hpos x.1.1 x.1.2 hx.1.2 x.2 hx₀, fun z hz ↦ hmin hz⟩
    · exact ⟨1, one_pos, fun x hx ↦ (h ⟨x, hx⟩).elim⟩
  obtain ⟨c, hc, hbound⟩ := hmin
  refine ⟨c, hc, fun t ht y hy v ↦ ?_⟩
  change c * ‖v‖ ^ 2 ≤ σ y ![v, J (t, y) v]
  by_cases hv : v = 0
  · subst v
    have hzero : σ y ![0, 0] = 0 := (σ y).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one
    simp [hzero]
  let w := ‖v‖⁻¹ • v
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hnorm.ne']
  have hvw : ‖v‖ • w = v := by simp [w, smul_smul, hnorm.ne']
  have hS' : ((t, y), w) ∈ S := ⟨⟨ht, hy⟩, by simpa only [mem_sphere, dist_zero_right] using hw⟩
  have hEq : σ y ![v, J (t, y) v] = ‖v‖ ^ 2 * f ((t, y), w) := by
    conv_lhs => rw [← hvw, map_smul]
    exact smul_applyTwo (σ y) ‖v‖ w (J (t, y) w)
  rw [hEq, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hbound _ hS') (sq_nonneg _)

end JainFirst.Floer.FixedChart
